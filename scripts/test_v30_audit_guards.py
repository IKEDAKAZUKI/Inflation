#!/usr/bin/env python3
"""Regression tests for the mandatory old-plus-new kernel audit."""
from v30_audit import validate_combined, V30_BEGIN, V30_END
from check_axioms import BEGIN, END


def run() -> int:
    old = {"Old.a", "Old.b"}
    new = {"New.a", "New.b"}
    def block(begin, end, names):
        return begin + "\n" + "\n".join(
            "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in sorted(names)) + "\n" + end + "\n"
    a = block(BEGIN, END, old)
    b = block(V30_BEGIN, V30_END, new)
    valid = a + b
    assert validate_combined(valid, old, new) == (2, 2)
    bad = {
        "old-only stale success": a,
        "new-only incomplete audit": b,
        "no final marker": valid.replace(V30_END, ""),
        "duplicate old block": a + a + b,
        "duplicate new block": a + b + b,
        "reverse blocks": b + a,
        "misordered new markers": valid.replace(V30_BEGIN, "TMP").replace(V30_END, V30_BEGIN).replace("TMP", V30_END),
        "missing old target": valid.replace("'Old.a'", "'Old.x'"),
        "missing new target": valid.replace("'New.a'", "'New.x'"),
        "duplicate old target": valid.replace("'Old.b'", "'Old.a'"),
        "duplicate new target": valid.replace("'New.b'", "'New.a'"),
        "new forbidden axiom": valid.replace("'New.b' depends on axioms: [propext", "'New.b' depends on axioms: [Injected.axiom"),
        "old forbidden axiom": valid.replace("'Old.b' depends on axioms: [propext", "'Old.b' depends on axioms: [Injected.axiom"),
        "truncated new dependency": valid.replace("'New.b' depends on axioms: [propext, Classical.choice, Quot.sound]", "'New.b' depends on axioms: [propext"),
        "proof escape suffix": valid + "sorryAx\n",
        "error prefix": "error: failed elaboration\n" + valid,
        "error suffix": valid + "error: failed elaboration\n",
        "record between blocks": a + "'Rogue.a' does not depend on any axioms\n" + b,
        "record after end": valid + "'Rogue.a' does not depend on any axioms\n",
    }
    for name, text in bad.items():
        try:
            validate_combined(text, old, new)
        except ValueError:
            continue
        raise AssertionError("Invalid audit accepted: " + name)
    for left, right in ((set(), new), (old, set()), (old, old)):
        try:
            validate_combined(valid, left, right)
        except ValueError:
            continue
        raise AssertionError("Empty/overlapping targets accepted")
    count = 1 + len(bad) + 3
    print(f"v30 additive audit guards OK: {count} tests")
    return count


if __name__ == "__main__":
    run()
