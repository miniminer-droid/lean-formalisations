#!/usr/bin/env python3
"""Exceptions to the strong form of Erdős Problem 699 with i = 2 and n = 2^a.

The strong form (Erdős-Szekeres) asks for a prime p > i dividing both C(n, i) and C(n, j).
For i = 2 and n = 2^a we have C(n, 2) = 2^(a-1) * (2^a - 1), so the only primes p > 2 available
are the prime factors of the Mersenne number M = 2^a - 1.  By Lucas' theorem a prime p does not
divide C(n, j) exactly when every base-p digit of j is at most the corresponding digit of n.
Since n = 1 (mod p^e) for every prime power p^e || M, such a j must be 0 or 1 modulo each p^e,
so there are only 2^omega(M) candidates below M and each is checked exactly.

Usage:
    python3 two_pow_exceptions.py search LO HI [TIMEOUT]   # all exponents LO..HI (needs cypari2)
    python3 two_pow_exceptions.py known                    # the 23 exponents 180 < a <= 1063 with
                                                           # 2^a - 1 = P * Q (no dependencies)

`search` factors 2^a - 1 with PARI and reports every j with 2 < j <= n/2 for which no odd prime
divides gcd(C(n, 2), C(n, j)).  A factorisation that exceeds TIMEOUT seconds is reported, never
silently skipped.
"""
import itertools
import signal
import sys


def digits_dominated(j, n, p):
    """True iff every base-p digit of j is <= the corresponding digit of n (so p does not
    divide C(n, j), by Lucas' theorem)."""
    while j:
        if j % p > n % p:
            return False
        j //= p
        n //= p
    return True


def crt(r1, m1, r2, m2):
    """Combine x = r1 (mod m1), x = r2 (mod m2) for coprime m1, m2."""
    t = ((r2 - r1) * pow(m1, -1, m2)) % m2
    return r1 + m1 * t, m1 * m2


def exceptions(a, factorisation):
    """All j with 2 < j <= 2^a / 2 such that no prime factor of 2^a - 1 divides C(2^a, j).
    `factorisation` is the complete list of (prime, exponent) for 2^a - 1."""
    n = 2 ** a
    prod = 1
    for p, e in factorisation:
        prod *= p ** e
    assert prod == n - 1, "factorisation does not multiply to 2^a - 1"
    moduli = [p ** e for p, e in factorisation]
    found = []
    for choice in itertools.product((0, 1), repeat=len(moduli)):
        r, m = 0, 1
        for c, q in zip(choice, moduli):
            r, m = crt(r, m, c, q)
        if 2 < r <= n // 2 and all(digits_dominated(r, n, p) for p, _ in factorisation):
            found.append(r)
    return sorted(found)


def search(lo, hi, timeout):
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)

    class Timeout(Exception):
        pass

    def handler(signum, frame):
        raise Timeout()

    signal.signal(signal.SIGALRM, handler)
    for a in range(lo, hi + 1):
        signal.alarm(timeout)
        try:
            f = pari.factor(2 ** a - 1)
            signal.alarm(0)
        except Timeout:
            print(a, "FACTORISATION TIMED OUT (not checked)", flush=True)
            continue
        fact = [(int(p), int(e)) for p, e in zip(f[0], f[1])]
        if len(fact) == 1 and fact[0][1] == 1:
            print(a, "Mersenne prime: no exceptions", flush=True)
            continue
        if len(fact) > 22:
            print(a, "TOO MANY PRIME FACTORS (not checked)", flush=True)
            continue
        print(a, "prime factors: %d" % len(fact), "exceptions:", exceptions(a, fact), flush=True)


# The exponents 180 < a <= 1063 for which 2^a - 1 is a product of two primes (OEIS A085724), with
# the smaller prime factor.  The cofactor is recomputed by exact division, so the two factors
# multiply to 2^a - 1 by construction.  That both factors are prime is taken from the published
# factorisation tables (Cunningham project); NearMiss.lean re-proves it for a = 227, 523, 727 and
# for the smaller factor when a = 997.
KNOWN_SMALL_FACTOR = {
    197: 7487,
    199: 164504919713,
    227: 26986333437777017,
    241: 22000409,
    269: 13822297,
    271: 15242475217,
    281: 80929,
    293: 40122362455616221971122353,
    347: 14143189112952632419639,
    373: 25569151,
    379: 180818808679,
    421: 614002928307599,
    457: 150327409,
    487: 4871,
    523: 160188778313202118610543685368878688932828701136501444932217468039063,
    727: 17606291711815434037934881872331611670777491166445300472749449436575622328171096762265466521858927,
    809: 4148386731260605647525186547488842396461625774241327567978137,
    881: 26431,
    971: 23917104973173909566916321016011885041962486321502513,
    983: 1808226257914551209964473260866417929207023,
    997: 167560816514084819488737767976263150405095191554732902607,
    1061: 46817226351072265620777670675006972301618979214252832875068976303839400413682313921168154465151768472420980044715745858522803980473207943564433,
    1063: 1485761479,
}


def known():
    hits = []
    for a, p in sorted(KNOWN_SMALL_FACTOR.items()):
        m = 2 ** a - 1
        assert m % p == 0
        q = m // p
        found = exceptions(a, [(p, 1), (q, 1)])
        if found:
            hits.append(a)
        print(a, "factors have", len(str(p)), "and", len(str(q)), "digits; exceptions:", found,
              flush=True)
    print("exponents with an exception:", hits)


if __name__ == "__main__":
    if len(sys.argv) >= 4 and sys.argv[1] == "search":
        search(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 120)
    elif len(sys.argv) == 2 and sys.argv[1] == "known":
        known()
    else:
        print(__doc__)
