# Runs General Decimal Arithmetic operations with CPython's decimal module
# (libmpdec) for Decimal.LibmpdecTest. Reads one request per line from stdin
# and writes one response line per request to stdout.
#
# Request:  <op> <precision> <rounding> <emax> <emin> <traps> <operand>...
# Response: ok <flags> <result>...
#           trap <flags> <trapped signals>
#
# Numbers are written as <sign><digits>E<exponent>, <sign>Inf or <sign>NaN, with
# <sign> + or -, and integer results as #<integer>. Signal lists are comma
# separated, "-" when empty. An emax or emin of "inf" disables that limit.

import decimal
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

ROUNDINGS = {
    "down": decimal.ROUND_DOWN,
    "half_up": decimal.ROUND_HALF_UP,
    "half_even": decimal.ROUND_HALF_EVEN,
    "ceiling": decimal.ROUND_CEILING,
    "floor": decimal.ROUND_FLOOR,
    "half_down": decimal.ROUND_HALF_DOWN,
    "up": decimal.ROUND_UP,
}

SIGNALS = [
    ("invalid_operation", decimal.InvalidOperation),
    ("division_by_zero", decimal.DivisionByZero),
    ("overflow", decimal.Overflow),
    ("underflow", decimal.Underflow),
    ("subnormal", decimal.Subnormal),
    ("inexact", decimal.Inexact),
    ("rounded", decimal.Rounded),
    ("clamped", decimal.Clamped),
]

SIGNAL_BY_NAME = dict(SIGNALS)


def number(token):
    sign = token[0]
    body = token[1:]
    if body in ("Inf", "NaN"):
        return decimal.Decimal(sign + body)
    digits, exp = body.split("E")
    return decimal.Decimal((0 if sign == "+" else 1, tuple(map(int, digits)), int(exp)))


def encode(value):
    if isinstance(value, str):
        return value
    if isinstance(value, int):
        return "#%d" % value
    sign = "-" if value.is_signed() else "+"
    if value.is_nan():
        return sign + "NaN"
    if value.is_infinite():
        return sign + "Inf"
    _, digits, exp = value.as_tuple()
    return "%s%sE%d" % (sign, "".join(map(str, digits)), exp)


def signal_names(signals):
    names = [name for name, signal in SIGNALS if signal in signals]
    return ",".join(names) or "-"


def context(precision, rounding, emax, emin, traps):
    traps = [] if traps == "-" else [SIGNAL_BY_NAME[name] for name in traps.split(",")]
    return decimal.Context(
        prec=int(precision),
        rounding=ROUNDINGS[rounding],
        Emax=decimal.MAX_EMAX if emax == "inf" else int(emax),
        Emin=decimal.MIN_EMIN if emin == "inf" else int(emin),
        capitals=1,
        clamp=0,
        flags=[],
        traps=traps,
    )


def to_integer(ctx, x):
    if x.is_finite() and x == x.to_integral_value():
        return [int(x)]
    return ["error"]


def from_integer(ctx, integer):
    return [decimal.Decimal(int(integer))]


OPS = {
    "add": lambda ctx, x, y: [ctx.add(x, y)],
    "sub": lambda ctx, x, y: [ctx.subtract(x, y)],
    "mult": lambda ctx, x, y: [ctx.multiply(x, y)],
    "div": lambda ctx, x, y: [ctx.divide(x, y)],
    "div_int": lambda ctx, x, y: [ctx.divide_int(x, y)],
    "rem": lambda ctx, x, y: [ctx.remainder(x, y)],
    "div_rem": lambda ctx, x, y: list(ctx.divmod(x, y)),
    "sqrt": lambda ctx, x: [ctx.sqrt(x)],
    "normalize": lambda ctx, x: [ctx.normalize(x)],
    "compare": lambda ctx, x, y: [ctx.compare(x, y)],
    "round": lambda ctx, x, places, rounding: [
        x.quantize(decimal.Decimal((0, (1,), -int(places))), ROUNDINGS[rounding], ctx)
    ],
    "max": lambda ctx, x, y: [ctx.max(x, y)],
    "min": lambda ctx, x, y: [ctx.min(x, y)],
    "abs": lambda ctx, x: [ctx.abs(x)],
    "negate": lambda ctx, x: [ctx.minus(x)],
    "apply_context": lambda ctx, x: [ctx.create_decimal(x)],
    "to_integer": to_integer,
    "from_integer": from_integer,
}

# Operands that aren't numbers, passed to the operation as they are.
RAW_OPERANDS = {"round": (1, 2), "from_integer": (0,)}


def run(line):
    op, precision, rounding, emax, emin, traps, *operands = line.split()
    ctx = context(precision, rounding, emax, emin, traps)
    raw = RAW_OPERANDS.get(op, ())
    args = [arg if i in raw else number(arg) for i, arg in enumerate(operands)]

    try:
        results = OPS[op](ctx, *args)
    except decimal.DecimalException:
        flags = [signal for _, signal in SIGNALS if ctx.flags[signal]]
        trapped = [signal for signal in flags if ctx.traps[signal]]
        return "trap %s %s" % (signal_names(flags), signal_names(trapped))

    flags = [signal for _, signal in SIGNALS if ctx.flags[signal]]
    return "ok %s %s" % (signal_names(flags), " ".join(map(encode, results)))


def main():
    for line in iter(sys.stdin.readline, ""):
        sys.stdout.write(run(line) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
