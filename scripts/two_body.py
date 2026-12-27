"""Exact check of the density and skew-transfer identities on two cubic tori.

The state is a nonconstant real symmetric vector, not a thermal state.
Only operator identities use this vector. All calculations are integral.
"""
from hashlib import sha256
from itertools import product


def equal(a, b, label):
    if a != b:
        raise ArithmeticError(f"{label}: {a} != {b}")


def check(side):
    sites = list(product(range(side), repeat=3))
    index = {x: i for i, x in enumerate(sites)}
    v = len(sites)
    r = range(v)
    # 2 exp(i theta) = C + i sqrt(q) S, including self-inverse characters.
    c, s, q = {3: ([2, -1, -1], [0, 1, -1], 3),
               4: ([2, 0, -2, 0], [0, 2, 0, -2], 1)}[side]

    def matrix(f):
        return [[f(i, j) for j in r] for i in r]

    def dot(a, b):
        return sum(a[i][j] * b[i][j] for i in r for j in r)

    def adjacent(axis, sign, x):
        y = list(x)
        y[axis] = (y[axis] + sign) % side
        return index[tuple(y)]

    neighbors = [[[adjacent(a, d, x) for d in (-1, 1)] for x in sites] for a in range(3)]

    def kinetic(a):
        return matrix(lambda i, j: -sum(a[k][j] for nn in neighbors for k in nn[i])
                      - sum(a[i][k] for nn in neighbors for k in nn[j]))

    def onsite(a):
        return matrix(lambda i, j: a[i][j] if i == j else 0)

    psi = matrix(lambda i, j: 1 + ((i+j+1)*(i*j+2) + (i-j)**2) % 19)
    gamma = matrix(lambda i, j: 2 * sum(psi[i][k] * psi[j][k] for k in r))
    bonds = [sum(gamma[i][k] for i in r for k in nn[i]) for nn in neighbors]
    equal(sum(bonds), -dot(psi, kinetic(psi)), "hopping")
    equal(sum(gamma[i][i] for i in r), 2 * dot(psi, psi), "particle count")

    def observables(f):
        def density(a):
            return matrix(lambda i, j: (f[i] + f[j]) * a[i][j])

        def skew(a):
            # Action on both coordinates of a symmetric tensor.
            row = [sum(w) for w in a]
            weighted = [sum(f[k] * a[i][k] for k in r) for i in r]
            return matrix(lambda i, j: f[i]*row[j] + f[j]*row[i] - weighted[j] - weighted[i])

        def moment(h, op):
            # For either C^t = C or C^t = -C expand [C^t, [H,C]].
            u = op(psi)
            return 2 * (dot(u, h(u)) - dot(u, op(h(psi))))

        equal(moment(onsite, density), 0, "density commutes with contact")
        return (dot(density(psi), skew(psi)), moment(kinetic, density),
                moment(kinetic, skew), moment(onsite, skew))

    digest = sha256()
    self_inverse = 0
    for p in sites[1:]:
        phase = [sum(a*b for a, b in zip(p, x)) % side for x in sites]
        cosine, sine = [c[k] for k in phase], [s[k] for k in phase]
        equal(sum(cosine), 0, "real mean")
        equal(sum(sine), 0, "imaginary mean")
        self_inverse += int(not any(sine))
        cost = [2-c[j] for j in p]
        eps = sum(cost)
        mix, density, transfer, contact = (
            a + q*b for a, b in zip(observables(cosine), observables(sine), strict=True))
        # Each quantity is four times the unnormalized expectation.
        kernel = matrix(lambda i, j: cosine[i]*cosine[j] + q*sine[i]*sine[j])
        equal(mix, sum((4-kernel[i][j])*gamma[i][j] for i in r for j in r), "mixed")
        equal(density, 4*sum(a*b for a, b in zip(cost, bonds)), "density kinetic")
        equal(transfer, 2*v*eps*mix, "transfer kinetic")
        # In this sector t_abcd = 2 psi(a,b) psi(c,d).
        direct = exchange = loss = 0
        for x in r:
            kx, px = kernel[x], psi[x]
            square = 0
            for i in r:
                ki, pi = kernel[i], psi[i]
                for j in r:
                    d = 4-kx[i]-kx[j]+ki[j]
                    square += d*d
                    direct += d*px[j]*px[i]
                    exchange += d*px[x]*pi[j]
                loss += v*(4+kx[i])*px[x]*px[i]
            if square > 64*v*v:
                raise ArithmeticError("Gram square bound")
        equal(contact, 2*(4*direct + 2*exchange - 2*loss), "transfer contact")
        digest.update(f"{p} {mix} {density} {transfer} {contact}\n".encode("ascii"))
    print(f"side={side} N=2 momenta={v-1} self_inverse={self_inverse} norm_sq={dot(psi, psi)}")
    print("mixed, density kinetic, transfer kinetic, transfer contact:", digest.hexdigest())


if __name__ == "__main__":
    check(3)
    check(4)
