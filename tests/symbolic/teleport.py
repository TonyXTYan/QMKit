"""Teleporting a register and swapping entanglement, derived with SymPy: `python3 tests/symbolic/teleport.py`.

Everything starts from the state of all qubits and the projection on what the middle finds. The formulas are those of `teleport` in python/qmkit, of
demos/parts/teleport-cat.js and of demos/parts/swapping.js, written out here once more and held against that. It needs SymPy and takes a few seconds. teleport.wls
beside it does the same in the Wolfram Language, and lean/QMKitChecks/TeleportRegister.lean proves it for any number of qubits.
"""
import itertools

import sympy as sp
from sympy import I, Matrix, Rational as R, conjugate, eye, kronecker_product as kron, sqrt, zeros

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        z = z.applyfunc(sp.simplify) if hasattr(z, "applyfunc") else sp.simplify(z)
        if z != 0 and z != zeros(*getattr(z, "shape", (1, 1))):
            raise AssertionError(f"{what}: {z} is not 0")
    passed += 1
    print("ok ", what)


one, X, Y, Z = eye(2), Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), Matrix([[1, 0], [0, -1]])
turns = [one, Z, X, Y]                                                                    # what each answer has done to Bob's qubit
bell = [Matrix([1, 0, 0, 1]) / sqrt(2), Matrix([1, 0, 0, -1]) / sqrt(2), Matrix([0, 1, 1, 0]) / sqrt(2), Matrix([0, 1, -1, 0]) / sqrt(2)]
phase = [1, 1, 1, -I]
q, r = sp.symbols("q r", nonnegative=True)
worn = lambda state, quality: quality * state * state.H + (1 - quality) * eye(4) / 4      # noqa: E731

# 1. ONE QUBIT, ENTANGLED WITH SOMETHING THAT STAYS ------------------------------------------------------------------------------------------------
c = Matrix(sp.symbols("c:4"))                                                             # any state of Charlie's qubit and Alice's, not normalised
for answer, found in enumerate(bell):
    whole = kron(c, bell[0])                                                              # Charlie, Alice, her half, Bob
    left = kron(one, found.H, one) * whole
    check(f"the answer {answer} leaves Charlie and Bob in the state that Charlie and Alice had, up to a half turn", left - phase[answer] / 2 * kron(one, turns[answer]) * c)

# 2. TWO QUBITS IN ANY STATE, ONE BY ONE -----------------------------------------------------------------------------------------------------------
for told in itertools.product(range(4), repeat=2):
    now = c
    for answer in told:                                                                   # the first qubit goes, and Bob's copy joins at the end
        now = Matrix([sum(conjugate(bell[answer][2 * s + a]) * now[2 * s + rest] * bell[0][2 * a + b] for s in range(2) for a in range(2)) for rest in range(2) for b in range(2)])
    goal = phase[told[0]] * phase[told[1]] / 4 * kron(turns[told[0]], turns[told[1]]) * c
    if sp.simplify(now - goal) != zeros(4, 1):
        raise AssertionError(told)
    flip, sign, count = 2 * (told[0] > 1) + (told[1] > 1), 2 * (told[0] % 2) + told[1] % 2, told.count(3)
    register = Matrix([(-I)**count * (-1)**bin(i & sign).count("1") * c[i ^ flip] for i in range(4)])       # `register`, as it is written
    if sp.simplify(register - kron(turns[told[0]], turns[told[1]]) * c) != zeros(4, 1):
        raise AssertionError(told)
check("both of two entangled qubits arrive, for each of the 16 lists of answers, and `register` is what they have become")
mean = sum((kron(turns[i], turns[k]) * c * c.H * kron(turns[i], turns[k]).H for i in range(4) for k in range(4)), zeros(4)) / 16
check("the mean over all answers is an even mixture", mean - (c.H * c)[0] * eye(4) / 4)

# 3. SWAPPING --------------------------------------------------------------------------------------------------------------------------------------
both, total = kron(worn(bell[0], q), worn(bell[0], r)), zeros(4)
signs = [(1, -1, 1), (-1, 1, 1), (1, 1, -1), (-1, -1, -1)]
for answer, found in enumerate(bell):
    look = kron(one, found.H, one)
    rho = look * both * look.H
    total += rho
    check(f"the answer {answer} has the chance 1/4 and leaves the outer two in that entangled state, worn by q·r", rho - worn(found, q * r) / 4)
    check("    and along x, y and z they come out as `swap` says", *[(4 * rho * kron(P, P)).trace() - s * q * r for P, s in zip((X, Y, Z), signs[answer])])
check("all four together are two separate coins", total - eye(4) / 4)
for m, k in itertools.product((0, 1), repeat=2):
    look = kron(one, one[:, m].T, one[:, k].T, one)
    rho = look * both * look.T
    check(f"looked at one by one, {m} and {k}: only z is left", rho.trace() - R(1, 4), *[(4 * rho * kron(P, P)).trace() - s for P, s in zip((X, Y, Z), (0, 0, (-1)**(m + k) * q * r))])
flipped = worn(bell[0], q).reshape(4, 4)
part = Matrix(4, 4, lambda i, k: flipped[(i & 2) + (k & 1), (k & 2) + (i & 1)])          # with Bob's half transposed
check("a worn pair is entangled above 1/3: the least eigenvalue of its partial transpose is (1 − 3q)/4", *[min(part.subs(q, v).eigenvals()) - (1 - 3 * v) / 4 for v in (R(1, 4), R(1, 3), R(1, 2), 1)])

# 4. WORN PAIRS ------------------------------------------------------------------------------------------------------------------------------------
check("a worn pair is a perfect one with the chance (1 + 3q)/4, and else one of the other three", worn(bell[0], q) - (1 + 3 * q) / 4 * bell[0] * bell[0].H - (1 - q) / 4 * sum((b * b.H for b in bell[1:]), zeros(4)))
check("so that is the share of the perfect pair in it", (bell[0].H * worn(bell[0], q) * bell[0])[0] - (1 + 3 * q) / 4)
a, b = sp.symbols("a b")
psi = Matrix([a, b])
came = (1 + 3 * q) / 4 * psi * psi.H + (1 - q) / 4 * sum((s * psi * psi.H * s.H for s in turns[1:]), zeros(2))
check("a digit is flipped with the chance (1 − q)/2", came[0, 0] - (1 + q) / 2 * a * conjugate(a) - (1 - q) / 2 * b * conjugate(b))
check("and the mean over all states of one qubit is `fidelity`", (2 * (1 + 3 * q) / 4 + 1) / 3 - (1 + q) / 2)
loss = sp.symbols("loss", nonnegative=True)
pair = worn(bell[0], q).reshape(4, 4)
alice = Matrix(2, 2, lambda i, k: sum(pair[2 * i + b, 2 * k + b] for b in range(2)))    # her half alone, once Bob's is lost
check("a pair with Bob's half lost now and then, and a coin in its place, is one of the quality (1 − loss)·q", (1 - loss) * pair + loss * kron(alice, eye(2) / 2) - worn(bell[0], (1 - loss) * q))
# A register: each list of half turns has its chance, and leaves a state at least partly as it was where it can.
chance = [(1 + 3 * q) / 4] + 3 * [(1 - q) / 4]
two = [(chance[i] * chance[k], kron(turns[i], turns[k])) for i in range(4) for k in range(4)]
ground = Matrix([1, 0, 0, 0])
check("two qubits in |00⟩ arrive with the fidelity ((1 + q)/2)², which is more than all pairs doing their part", sum(p * ((ground.H * P * ground)[0])**2 for p, P in two) - ((1 + q) / 2)**2)
check("the mean over all states of two is (4·intact + 1)/5", sum(p * (P.trace() * P.H.trace() + 4) for p, P in two) / 20 - (4 * ((1 + 3 * q) / 4)**2 + 1) / 5)

print(f"\n{passed} checks passed")
