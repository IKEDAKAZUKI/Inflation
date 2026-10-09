#!/usr/bin/env python3
"""Synthetic mutation tests for the mandatory THREE-generation audit."""
from itertools import permutations
from check_axioms import BEGIN, END
from v30_audit import V30_BEGIN, V30_END
from v31_audit import V31_BEGIN, V31_END, validate_combined


def run() -> int:
    sets = ({"Old.a", "Old.b"}, {"V30.a", "V30.b"}, {"V31.a", "V31.b"})
    markers = ((BEGIN, END), (V30_BEGIN, V30_END), (V31_BEGIN, V31_END))
    def block(pair, names):
        return pair[0] + "\n" + "\n".join(
            f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for n in sorted(names)) + "\n" + pair[1] + "\n"
    blocks = [block(m, s) for m, s in zip(markers, sets)]
    text = "".join(blocks)
    assert validate_combined(text, *sets) == (2, 2, 2)
    bad = {"stale v30 success": blocks[0] + blocks[1], "only latest": blocks[2]}
    for i in range(3):
        bad[f"omit block {i}"] = "".join(b for j, b in enumerate(blocks) if i != j)
        bad[f"duplicate block {i}"] = text + blocks[i]
        for marker in markers[i]:
            bad[f"omit marker {marker}"] = text.replace(marker, "")
        name = sorted(sets[i])[0]
        other = sorted(sets[i])[1]
        bad[f"missing target {i}"] = text.replace(name, name + "Extra")
        bad[f"duplicate target {i}"] = text.replace(other, name)
        bad[f"forbidden axiom {i}"] = text.replace(
            f"'{name}' depends on axioms: [propext", f"'{name}' depends on axioms: [Injected.axiom")
        bad[f"truncation {i}"] = text.replace(
            f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
            f"'{name}' depends on axioms: [propext")
    for order in permutations(range(3)):
        if order != (0, 1, 2):
            bad[f"order {order}"] = "".join(blocks[i] for i in order)
    for position in range(4):
        for injected in ("error: elaboration failed\n", "sorryAx\n",
                         "'Rogue.target' does not depend on any axioms\n"):
            bad[f"injection {position} {injected}"] = "".join(blocks[:position]) + injected + "".join(blocks[position:])
    for name, mutated in bad.items():
        try:
            validate_combined(mutated, *sets)
        except ValueError:
            continue
        raise AssertionError("Invalid audit accepted: " + name)
    invalid_sets = [(set(), sets[1], sets[2]), (sets[0], set(), sets[2]),
                    (sets[0], sets[1], set()), (sets[0], sets[0], sets[2]),
                    (sets[0], sets[1], sets[0]), (sets[0], sets[1], sets[1])]
    for case in invalid_sets:
        try:
            validate_combined(text, *case)
        except ValueError:
            continue
        raise AssertionError("Empty or overlapping manifests accepted")
    count = 1 + len(bad) + len(invalid_sets)
    print(f"v31 three-generation audit guards OK: {count} tests")
    return count

if __name__ == "__main__":
    run()
