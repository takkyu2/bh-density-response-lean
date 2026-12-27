"""Re-elaborate the independent specification under a fresh namespace.

Only the public Solution theorems may fill the statement slots. No project
definition in the specification is changed. The generated file is temporary.
"""
import json
from pathlib import Path
import sys


ARGUMENTS = {
    "full_sector": "L N",
    "physical_model": "L N t U ht",
    "canonical_state": "L N g T",
    "density_mode": "L N g p i k",
    "sum_rule": "L N g T p",
    "basis_independence": "L N g T p E U hu hd f",
    "general_response": "L N g T ω p hn hg hT hp hω",
    "contact_and_order": "L N g T hn hr hg hs hT hu",
    "density_response": "L N g T hn hr hg hs hT hu p hp",
    "positive_frequency": "L N g T hn hr hg hs hT hu p hp",
    "sharpened": "L N g T hn hr hg hs hT hu p hp",
    "single_channel": "L N g T hn hr hg hs hT hu p hp E U hv hd",
    "arbitrary_window": "L N g T hn hr hg hs hT hu p hp ω hω",
    "ground_excitation": "L N g hn hr hg hs p hp",
    "infrared_response": "g T r hg hs hr hu hT hw p hp he",
    "fundamental": "g r hg hs hr hu j δ hδ",
    "unit_filling": "L j g hg hs",
}


def restate():
    source = Path("Challenge.lean").read_text(encoding="utf-8")
    names = json.loads(Path("comparator.json").read_text())["theorem_names"]
    if names != ["BH.Response." + key for key in ARGUMENTS]:
        raise ValueError("Public theorem inventory changed")
    source = source.replace("public import Mathlib", "public import Mathlib\npublic import Solution")
    source = source.replace("namespace BH", "namespace Independent").replace("end BH", "end Independent")
    for name, args in zip(names, ARGUMENTS.values(), strict=True):
        source = source.replace(" := by sorry", f" :=\n  _root_.{name} {args}", 1)
    if "sorry" in source:
        raise ValueError("Unfilled statement")
    source += "\nset_option pp.fullNames true\n"
    return source + "".join(f"#print axioms Independent.Response.{key}\n" for key in ARGUMENTS)


if __name__ == "__main__":
    sys.stdout.write(restate())
