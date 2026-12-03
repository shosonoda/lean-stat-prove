#!/usr/bin/env python3
"""Escape bare underscores inside backticked code spans of blueprint docstrings.

The PDF build of the blueprint fails on a bare `_` in text mode (see AGENTS.md). This script
rewrites, in the Lean sources, the backticked spans of (a) `statement := /-- ... -/` blocks
and (b) the step docstrings inside tactic proofs (indented `/-- ... -/`), replacing `_` by
`\\_`. Ordinary declaration docstrings (column 0, or structure fields) are left alone.

Usage: python3 script/fix_blueprint_tex.py [--check]
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOC = re.compile(r"/--.*?-/", re.S)
TICK = re.compile(r"`([^`\n]*)`")


def fix_span(m):
    return "`" + re.sub(r"(?<!\\)_", r"\\_", m.group(1)) + "`"


def process(src):
    out, pos, n = [], 0, 0
    for m in DOC.finditer(src):
        line_start = src.rfind("\n", 0, m.start()) + 1
        before = src[line_start:m.start()]
        is_statement = before.rstrip().endswith("statement :=")
        is_step = before != "" and before.strip(" \t·") == ""
        if not (is_statement or is_step):
            continue
        new = TICK.sub(fix_span, m.group(0))
        if new != m.group(0):
            n += 1
        out.append(src[pos:m.start()])
        out.append(new)
        pos = m.end()
    out.append(src[pos:])
    return "".join(out), n


def main():
    check = "--check" in sys.argv
    total = 0
    for path in sorted(glob.glob(os.path.join(ROOT, "LeanStatProve", "**", "*.lean"), recursive=True)):
        src = open(path, encoding="utf-8").read()
        new, n = process(src)
        if n:
            total += n
            print("%s: %d docstring(s)" % (os.path.relpath(path, ROOT), n))
            if not check:
                open(path, "w", encoding="utf-8").write(new)
    print("%s %d docstring(s)" % ("would fix" if check else "fixed", total))
    return 1 if (check and total) else 0


if __name__ == "__main__":
    sys.exit(main())
