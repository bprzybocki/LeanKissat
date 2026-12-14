#!/usr/bin/env python3
"""Distribution of the kitten differential test: replays a script next to the
output of a driver and counts results.  usage: stats.py <script> <output>"""

import collections
import sys

ONE_LINE = {"new", "pick", "solve", "core", "coreids", "shrink", "shuffle",
            "value", "model", "fixed", "flip", "failed", "status", "ticks"}


def main():
    script = [l.split() for l in open(sys.argv[1]) if l.strip()]
    out = [l.rstrip("\n") for l in open(sys.argv[2])]
    pos = 0
    terminated = False
    limited = False
    sequences = 0
    solve = collections.Counter()
    cores = collections.Counter()
    shrinks_per_seq = collections.Counter()
    shrinks = 0
    count = collections.Counter()
    for ws in script:
        cmd = ws[0]
        if cmd == "coreclauses":
            while out[pos].startswith("c "):
                pos += 1
            line = out[pos]
            pos += 1
            if line != "skip":
                count["core clause traversals"] += 1
            continue
        if cmd not in ONE_LINE:
            if cmd == "terminate":
                terminated = ws[1] != "0"
            elif cmd == "limit":
                limited = int(ws[1]) < (1 << 64) - 1 - 2
            elif cmd in ("nolimit", "clear"):
                limited = False
            continue
        line = out[pos].split()
        pos += 1
        if cmd == "new":
            if sequences:
                shrinks_per_seq[shrinks] += 1
            sequences += 1
            shrinks = 0
            terminated = limited = False
        elif cmd == "solve":
            res = int(line[1])
            if res == 0:
                solve["0 (terminated)" if terminated else "0 (ticks limit)"] += 1
            else:
                solve[str(res)] += 1
        elif cmd == "core" and line[0] == "core":
            o = int(line[1])
            b = "0" if o == 0 else "1-2" if o <= 2 else "3-5" if o <= 5 else \
                "6-10" if o <= 10 else ">10"
            cores[b] += 1
        elif cmd == "shrink" and line[0] == "shrink":
            shrinks += 1
            count["shrinks"] += 1
        elif cmd == "pick":
            count["pick checks"] += 1
        elif cmd == "coreids" and line[0] == "ids":
            count["core id traversals"] += 1
        elif cmd == "flip" and line[0] == "flip":
            count["flips " + ("succeeded" if line[2] == "1" else "failed")] += 1
        elif cmd == "failed" and line[0] == "failed":
            count["failed queries " + ("true" if line[2] == "1" else "false")] += 1
        elif cmd == "model" and line[0] == "model":
            count["models"] += 1
        elif cmd == "fixed" and line[0] == "fixed" and line[2] != "0":
            count["fixed literals found"] += 1
        if line and line[0] == "skip":
            count["skipped " + cmd] += 1
    print(f"sequences {sequences - 1}")
    print("solve results:", ", ".join(f"{k}: {v}" for k, v in sorted(solve.items())))
    print("core sizes (original clauses):",
          ", ".join(f"{k}: {cores[k]}" for k in ["0", "1-2", "3-5", "6-10", ">10"]))
    print("shrinking rounds per sequence:",
          ", ".join(f"{k}: {v}" for k, v in sorted(shrinks_per_seq.items())))
    for k, v in sorted(count.items()):
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
