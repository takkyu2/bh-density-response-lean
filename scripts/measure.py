"""Record elapsed time, GNU time and sampled aggregate RSS of one Linux job."""
import os
from pathlib import Path
import subprocess
import sys
import time


def tree(root):
    todo = [root]
    seen = set()
    rss = 0
    names = []
    while todo:
        pid = todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        proc = Path("/proc") / str(pid)
        try:
            rss += int((proc / "statm").read_text().split()[1])
            names.append((proc / "comm").read_text().strip())
            # Only descend from this job. Never enumerate other users' processes.
            for tasks in (proc / "task").iterdir():
                try:
                    todo.extend((tasks / "children").read_text().split())
                except (OSError, IndexError, ValueError):
                    pass
        except (OSError, IndexError, ValueError):
            pass
    return rss * (os.sysconf("SC_PAGE_SIZE") // 1024), names


def run(label):
    log = Path(".lake/audit")
    log.mkdir(exist_ok=True, parents=True)
    time_file = log / (label + ".time")
    output = log / (label + ".log")
    start = time.monotonic()
    memory, peak_lean, peak_ron, samples = 0, 0, 0, 0
    with output.open("wb") as f:
        with subprocess.Popen(["/usr/bin/time", "-v", "-o", time_file, "./scripts/" + label + ".sh"],
                              stdout=f, stderr=subprocess.STDOUT) as job:
            while job.poll() is None:
                rss, names = tree(str(job.pid))
                samples += 1
                memory = max(memory, rss)
                peak_lean = max(peak_lean, names.count("lean"))
                peak_ron = max(peak_ron, names.count("con-ron"))
                try:
                    job.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
    with time_file.open("a") as f:
        print(f"Elapsed by monotonic clock (seconds): {time.monotonic()-start:.2f}", file=f)
        print("Samples of visible descendants at about 0.5 s intervals:", samples, file=f)
        print("Maximum sampled sum of RSS (KiB, includes shared pages per process):", memory, file=f)
        print("Largest sampled count of lean processes:", peak_lean, file=f)
        print("Largest sampled count of con-ron processes:", peak_ron, file=f)
    print(time_file.read_text(), end="")
    print("Full output:", output)
    return job.returncode


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in {"verify", "compare"}:
        raise SystemExit("usage: python3 -B scripts/measure.py verify|compare")
    raise SystemExit(run(sys.argv[1]))
