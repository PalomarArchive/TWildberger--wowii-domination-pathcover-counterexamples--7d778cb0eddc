# Public Exposition & Specification Audit — Written on the Wall II Conjectures 234, 248, and 264

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 1. Mathematical Context & Counterexamples

Ermelinda DeLaVina's *Written on the Wall II* (Graffiti.pc) catalog poses conjectured lower bounds on the **total domination number** $\gamma_t(G)$ in terms of periphery eccentricity, modal vertex degree, vertex-disjoint path covers under girth constraints, and center/periphery average distances. All three target conjectures (`234`, `248`, `264`) are refuted unconditionally by explicit finite graphs:

| Conjecture | Claimed Lower Bound on $\gamma_t(G)$ | Hypotheses | Counterexample $G$ | Invariant Value vs. $\gamma_t(G)$ |
| :--- | :--- | :--- | :--- | :--- |
| **WOWII 234** | $\mathrm{ecc}(B) / \mathrm{modemin}(G) \le \gamma_t(G)$ | Connected, $|V| \ge 2$ | $15$-vertex $3$-branch tree (`Fin 15`) | $\mathrm{ecc}(B) / \mathrm{modemin} \ge 7 / 1 = 7 > 6 \ge \gamma_t$ |
| **WOWII 248** | $\sqrt{2 p(G)} \le \gamma_t(G)$ | Connected, $\mathrm{girth}(G) \ge 6$ | $C_6$ + $10$ pendant leaves at $0$ (`Fin 16`) | $p(G) \ge 9 \implies \sqrt{2 p(G)} \ge \sqrt{18} > 4 \ge \gamma_t$ |
| **WOWII 264** | $\lfloor \overline{d}(C) + \overline{d}(B) \rfloor \le \gamma_t(G)$ | Connected, $|V| \ge 2$ | $17$-vertex $3$-branch tree (`Fin 17`) | $\lfloor 21/8 + 31/7 \rfloor = \lfloor 395/56 \rfloor = 7 > 6 \ge \gamma_t$ |

### Combinatorial Leaf-Endpoint Argument for Path Cover Number (`conjecture248`)

In $G_{248}$, let $L = \{6, \dots, 15\}$ ($|L| = 10$) be the pendant leaves whose unique neighbor in $G_{248}$ is vertex $0$. For any simple path $p : G_{248}.\mathrm{Walk}\ u\ v$ (`p.IsPath`) with support finset $s$:
1. **Leaves Cannot Be Internal Path Vertices:** If $x \in L$ appeared strictly between vertices $a$ and $d$ along $p$, then $G_{248}.\mathrm{Adj}\ a\ x$ and $G_{248}.\mathrm{Adj}\ x\ d$ would force $a = 0 = d$, repeating $0$ in `p.support` and contradicting `p.IsPath`. Hence $s \cap L \subseteq \{u, v\}$, giving $|s \cap L| \le 2$ for every path $s$ in any path cover $P$.
2. **Paths Avoiding $0$ Contain at Most One Leaf in $L$:** If $0 \notin s$ and $p$ had positive length starting at $u \in L$, its first step would enter $0 \in s$, a contradiction; thus $s \cap L \subseteq \{v\}$ and $|s \cap L| \le 1$.
3. **Disjoint Cover Counting:** In any vertex-disjoint path cover $P$ of $G_{248}$, pairwise disjointness implies at most one $s_0 \in P$ contains $0$. Summing over $P$ yields $10 = |L| \le \sum_{s \in P} |s \cap L| \le 2 + (|P| - 1) \cdot 1 = |P| + 1$, so $p(G_{248}) \ge 9$.

## 2. Specification Audit Against `FormalConjectures` & `FormalConjecturesForMathlib`

1. **Inlined `SimpleGraph` Helper Definitions (`Challenge.lean` & `Solution.lean`):**
   - `SimpleGraph.IsTotalDominating`, `SimpleGraph.IsTotalNDominatingSet`, and `SimpleGraph.totalDominationNumber`: copied character-for-character from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`.
   - `SimpleGraph.maxEccentricityVertices`: copied verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Eccentricity.lean` (`{v : α | G.eccent v = G.ediam}`).
   - `SimpleGraph.IsPathCover` and `SimpleGraph.pathCoverNumber`: copied verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/PathCover.lean`. Note `sInf` nonemptiness is explicitly established via the singleton-vertex `Walk.nil` cover `exists_isPathCoverMirror` so `le_csInf` applies without `sInf ∅ = 0` vacuity.
   - `SimpleGraph.Connected`, `SimpleGraph.degree`, `SimpleGraph.dist`, `SimpleGraph.edist`, `SimpleGraph.eccent`, `SimpleGraph.ediam`, `SimpleGraph.radius`, `SimpleGraph.center`, `SimpleGraph.girth`, `SimpleGraph.Walk.IsPath`, `Int.floor`, and `Real.sqrt`: resolved directly from stock `Mathlib` `v4.36.0`.
2. **Compile-Time Skeleton & Axiom Audit (`Audit.lean`):**
   - Verifies byte-for-byte identity between `Challenge.lean` and `Solution.lean` across every helper definition and all three upstream theorem declarations (`WrittenOnTheWallII.GraphConjecture{234,248,264}.conjecture{234,248,264}`).
   - Verifies via `Lean.collectAxioms` that all three theorems depend strictly on standard axioms within `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.
