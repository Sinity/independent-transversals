"""Numbers of Table 2 and of the estimate (9.1), in rational arithmetic. Python 3, no packages."""
from fractions import Fraction as F


def exp_low(t, terms=32):
    """A lower bound for exp(t), t >= 0: a partial sum of the series."""
    total = term = F(1)
    for i in range(1, terms):
        term *= t / i
        total += term
    return total


def log_below(z, t):
    """Proves log z < t for t >= 0."""
    return z < exp_low(F(t))


LOG2 = sum(F(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(4))   # partial sum of 2 artanh(1/3)
k, p, alpha = 88, F(1, 88), F("0.72")
checks = {"log 2 > 0.693": LOG2 > F("0.693")}


def g_and_e(b, e):
    return 1 - b - e / b, e


def r_below(b, e, bound):
    g, e = g_and_e(b, e)
    return g > 0 and e < b * b and log_below(1 + e / (g + e), bound)


def row(h, g_low, r_up, logs, total):
    h = F(h)
    q = 1 - h / k
    b, e = alpha / q, 2 * p / q**2
    g, _ = g_and_e(b, e)
    name = f"h = {h}: "
    checks[name + "G0"] = g > F(g_low)
    checks[name + "1/2 <= B < 1"] = F(1, 2) <= b < 1
    checks[name + "R"] = r_below(b, e, r_up)
    if len(logs) == 2:
        v = 2 * h + 2
        checks[name + "logarithms"] = log_below(k / h, logs[0]) and log_below(2 * k * h / v, logs[1])
        tail = p * (h * (1 + F(logs[0])) + v * (1 + F(logs[1])))
        checks[name + "mass"] = 2 / alpha + 2 / (alpha * k - 2) < h
    else:
        checks[name + "logarithm"] = log_below(F(2 * k), logs[0])
        tail = p * h * (1 + F(logs[0]))
        checks[name + "mass"] = 4 / alpha < h
    checks[name + "total"] = F(r_up) + tail < F(total) < LOG2


row("2.82", "0.22", "0.094", ("3.45", "4.18"), "0.687")
row("5.56", "0.19", "0.111", ("5.18",), "0.502")

# (9.1) and the penalty of Section 9
log_k = F("4.48")
q = 1 - 4 * p
b, e = 1 / (2 * q), 2 * p / q**2
g, _ = g_and_e(b, e)
checks["log 88 < 4.48"] = log_below(F(88), log_k)
checks["(9.1): 2p/q <= B, G0 > 0.42, E < 0.025"] = 2 * p / q <= b and g > F("0.42") and e < F("0.025")
checks["(9.1) < 0.31"] = 4 * p * (1 + log_k) + e / (g + e) < F("0.31")
checks["penalty at p < 0.23"] = (2 + 4 * log_k) / k < F("0.23")
checks["0.23 + 0.31 < log 2"] = F("0.54") < LOG2

if __name__ == "__main__":
    for name, good in checks.items():
        print("ok  " if good else "FAIL", name)
    assert all(checks.values())
    print("ALL OK", len(checks))
