/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Lattice.Nat
import WowiiProofs

/-!
# Written on the Wall II: Complete `0`-Placeholder Solution Module (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges all three counterexample
disproofs (`conjecture234`, `conjecture248`, and `conjecture264`) via `WowiiProofs`.
-/

@[expose] public section

namespace SimpleGraph

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end Domination

section Eccentricity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end Eccentricity

section PathCover

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end PathCover

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture234

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 234](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\gamma_t(G) \ge \frac{\mathrm{ecc}(B)}{\mathrm{modemin}(G)},$$
where $\gamma_t(G)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$, and
$\mathrm{modemin}(G)$ is the smallest most frequent degree.

The claim is false. Take a vertex $r$ with three branches: a path $r a b c$ where $c$ carries three
leaves, a path $r x y$ where $y$ carries a leaf and a pendant path of length $2$, and a path of
length $3$ ($15$ vertices, a tree). Here $\gamma_t = 6$ and $\mathrm{ecc}(B) = 7$. The degrees $1$
and $2$ both occur $6$ times, so the smallest most frequent degree is $1$ and the right side is $7$.
-/
theorem conjecture234 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemin := sInf {d | ∃ v, (∀ u, f (G.degree u) ≤ f (G.degree v)) ∧ G.degree v = d}
      (eccB : ℝ) / modemin ≤ G.totalDominationNumber := by
  exact WowiiProofs.conjecture234_proof
    (fun G D hD => Nat.sInf_le ⟨D, ⟨fun v => by
      obtain ⟨w, hw, ha⟩ := hD v; exact ⟨w, Finset.mem_coe.mpr hw, ha⟩, rfl⟩⟩)

end WrittenOnTheWallII.GraphConjecture234

namespace WrittenOnTheWallII.GraphConjecture248

open SimpleGraph

/--
WOWII [Conjecture 248](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\mathrm{girth}(G) \ge 6$,
$$\gamma_t(G) \ge \sqrt{2 p(G)},$$
where $\gamma_t(G)$ is the total domination number and $p(G)$ is the path covering number (the
minimum number of vertex-disjoint paths that cover all vertices). Here $\mathrm{girth}(G)$ is the
length of a shortest cycle, and `SimpleGraph.girth` is $0$ for an acyclic graph, so trees are
excluded.

The claim is false. Let $G$ be the $6$-cycle with $10$ pendant vertices attached to one cycle
vertex $v$, so $n = 16$ and $\mathrm{girth}(G) = 6$. Then
$\gamma_t(G) = 4$. Only one path of a cover passes through $v$, and it contains at most two
pendant vertices, so $p(G) \ge 9$ and $\sqrt{2 p(G)} \ge \sqrt{18} > 4$.
-/
theorem conjecture248 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      √(2 * (G.pathCoverNumber : ℝ)) ≤ G.totalDominationNumber := by
  exact WowiiProofs.conjecture248_proof
    (fun G D hD => Nat.sInf_le ⟨D, ⟨fun v => by
      obtain ⟨w, hw, ha⟩ := hD v; exact ⟨w, Finset.mem_coe.mpr hw, ha⟩, rfl⟩⟩)

end WrittenOnTheWallII.GraphConjecture248

namespace WrittenOnTheWallII.GraphConjecture264

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 264](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\gamma_t(G) \ge \left\lfloor \overline{d}(C) + \overline{d}(B) \right\rfloor,$$
where $\gamma_t(G)$ is the total domination number, $C$ and $B$ are the center and the periphery,
and $\overline{d}(X)$ is the average over the vertices $v$ outside $X$ of the distance from $v$ to
$X$ ($0$ if $X$ contains every vertex).

The claim is false. Take a vertex $r$ with three branches: a path $r a b c$ where $c$ carries two
leaves, a path of length $4$, and a path $r x y$ where $y$ carries five leaves ($17$ vertices, a
tree). Here $\gamma_t = 6$, while $\overline{d}(C) = 21/8$ and $\overline{d}(B) = 31/7$, so the
right side is $7$.
-/
theorem conjecture264 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let avg : Finset α → ℝ := fun X =>
        (∑ v ∈ Finset.univ.filter (· ∉ X), (sInf {d | ∃ x ∈ X, G.dist x v = d} : ℝ)) /
          (Finset.univ.filter (· ∉ X)).card
      ⌊avg C + avg B⌋ ≤ (G.totalDominationNumber : ℤ) := by
  exact WowiiProofs.conjecture264_proof
    (fun G D hD => Nat.sInf_le ⟨D, ⟨fun v => by
      obtain ⟨w, hw, ha⟩ := hD v; exact ⟨w, Finset.mem_coe.mpr hw, ha⟩, rfl⟩⟩)

end WrittenOnTheWallII.GraphConjecture264
