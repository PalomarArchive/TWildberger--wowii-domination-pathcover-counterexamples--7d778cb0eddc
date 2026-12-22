# Written on the Wall II: Counterexample Disproofs of Domination & Path-Cover Conjectures 234, 248, and 264 (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the counterexample disproofs for three total-domination, eccentricity/center, and path-cover conjectures from Ermelinda DeLaVina's [*Written on the Wall II (Conjectures of Graffiti.pc)*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), aligned character-for-character with `FormalConjectures/WrittenOnTheWallII/GraphConjecture{234,248,264}.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Domination,Eccentricity,PathCover}.lean`.

## Verified Public Theorems (`comparator.json`)

1. **`WrittenOnTheWallII.GraphConjecture234.conjecture234`**:
   Disproves $\gamma_t(G) \ge \mathrm{ecc}(B) / \mathrm{modemin}(G)$ for connected graphs on $|V| \ge 2$ via an explicit $15$-vertex $3$-branch tree on `Fin 15` with periphery $B = \{4, 5, 6, 11\}$, $\mathrm{ecc}(B) \ge 7$ (attained at leaf $14$), tied modal degree frequencies $f(1) = f(2) = 6$ so $\mathrm{modemin}(G) = 1$, and $6$-vertex total dominating set $\{2, 3, 8, 10, 12, 13\}$ ($\gamma_t \le 6 < 7$).
2. **`WrittenOnTheWallII.GraphConjecture248.conjecture248`**:
   Disproves $\gamma_t(G) \ge \sqrt{2 p(G)}$ for connected graphs of girth $\ge 6$ via the $16$-vertex unicyclic graph on `Fin 16` formed by attaching $10$ pendant leaves $\{6, \dots, 15\}$ to vertex $0$ of the $6$-cycle $0\text{--}1\text{--}2\text{--}3\text{--}4\text{--}5\text{--}0$ (bipartite and $C_4$-free, hence $\mathrm{girth}(G) \ge 6$). Proves by walk induction that pendant leaves on any duplicate-free path (`Walk.IsPath`) must be endpoints—at most $2$ on the unique cover path containing $0$ and at most $1$ on every other path—giving $p(G) \ge 9$ and $\sqrt{2 p(G)} \ge \sqrt{18} > 4 \ge \gamma_t(G)$ (witnessed by $\{0, 1, 3, 4\}$).
3. **`WrittenOnTheWallII.GraphConjecture264.conjecture264`**:
   Disproves $\gamma_t(G) \ge \lfloor \overline{d}(C) + \overline{d}(B) \rfloor$ for connected graphs on $|V| \ge 2$ via an explicit $17$-vertex $3$-branch tree on `Fin 17` with center $C = \{0\}$ ($\overline{d}(C) = 42/16 = 21/8$), periphery $B = \{4, 5, 9\}$ ($\overline{d}(B) = 62/14 = 31/7$), $\lfloor 21/8 + 31/7 \rfloor = \lfloor 395/56 \rfloor = 7$, and $6$-vertex total dominating set $\{2, 3, 7, 8, 10, 11\}$ ($\gamma_t \le 6 < 7$).

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
