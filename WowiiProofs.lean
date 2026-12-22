/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Explicit Counterexample Proofs for Written on the Wall II Conjectures 234, 248, and 264

Constructs three explicit finite graphs over `Fin 15`, `Fin 16`, and `Fin 17` and proves all three
counterexample refutations unconditionally over stock Mathlib `v4.36.0` with `0` `sorry`, `0`
`native_decide`, `O(diam)` rooted-tree LCA distance certificates, and a combinatorial leaf-endpoint
bound on simple path covers.
-/

@[expose] public section

namespace WowiiProofs

open SimpleGraph

/-! ## Section 1: Reusable Finite-Graph & Tree-Metric Infrastructure -/

/-- Build a `SimpleGraph (Fin n)` from a symmetric, irreflexive Boolean adjacency predicate. -/
def ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm.symm u v h := by rw [hsym v u]; exact h
  loopless.irrefl u h := by rw [hirr u] at h; cases h

instance instDecidableRelOfAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    DecidableRel (ofAdj adj hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (adj u v = true))

lemma degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr).degree v = (Finset.univ.filter fun w => adj v w = true).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter]
  simp [ofAdj]

/-- A finite graph on `Fin n` with a depth-decreasing parent hop toward `0` is connected. -/
lemma connected_of_parent {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ 0 → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    G.Connected := by
  have hreach : ∀ k (v : Fin n), depth v ≤ k → G.Reachable v 0 := by
    intro k
    induction k with
    | zero =>
      intro v _
      by_cases h0 : v = 0
      · subst h0; exact Reachable.refl 0
      · exfalso; have := (hstep v h0).2; omega
    | succ k ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact Reachable.refl 0
      · obtain ⟨hadj, hlt⟩ := hstep v h0
        exact hadj.reachable.trans (ih (parent v) (by omega))
  exact Connected.mk (fun u v => (hreach (depth u) u le_rfl).trans (hreach (depth v) v le_rfl).symm)

/-- Count `Nat.card G.edgeSet` via an explicit `Finset (Sym2 (Fin n))`. -/
lemma natCard_edgeSet_eq {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    (hE : ∀ u v : Fin n, s(u, v) ∈ E ↔ G.Adj u v) :
    Nat.card G.edgeSet = E.card := by
  have hset : (E : Set (Sym2 (Fin n))) = G.edgeSet := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    exact hE u v
  rw [← hset, Nat.card_eq_fintype_card]
  simp

/-- Along any walk in a `2`-colored graph, walk length is even iff endpoints share color. -/
lemma walk_even_iff_color_eq {n : ℕ} {G : SimpleGraph (Fin n)} (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col v = !col u) {u v : Fin n} (p : G.Walk u v) :
    Even p.length ↔ col u = col v := by
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    rw [Walk.length_cons, Nat.even_add_one, ih, hcol a b hadj]
    cases col a <;> cases col c <;> simp

/-- Climb `k` parent pointers in a rooted tree on `Fin n`. -/
def climb {n : ℕ} (parent : Fin n → Fin n) : ℕ → Fin n → Fin n
  | 0, u => u
  | k + 1, u => climb parent k (parent u)

/-- Depth of the lowest common ancestor of equal-depth ancestors `u, v` within `fuel` steps. -/
def lcaDepthAux {n : ℕ} (parent : Fin n → Fin n) (depth : Fin n → ℕ) :
    ℕ → Fin n → Fin n → ℕ
  | 0, _, _ => 0
  | fuel + 1, u, v =>
    if u == v then depth u
    else lcaDepthAux parent depth fuel (parent u) (parent v)

/-- Pure `ℕ` rooted-tree distance formula avoiding `Finset` reduction inside kernel `decide`. -/
def treeDist {n : ℕ} (parent : Fin n → Fin n) (depth : Fin n → ℕ) (u v : Fin n) : ℕ :=
  let du := depth u
  let dv := depth v
  let u' := climb parent (du - dv) u
  let v' := climb parent (dv - du) v
  du + dv - 2 * lcaDepthAux parent depth (min du dv) u' v'

/-- Certify `G.dist u v = d u v` on a connected graph via `1`-step descent and `1`-Lipschitz bounds. -/
lemma dist_eq_of_step_and_lip {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (d : Fin n → Fin n → ℕ)
    (h0 : ∀ u, d u u = 0)
    (hstep : ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v)
    (hlip : ∀ u w, G.Adj u w → ∀ v, d u v ≤ d w v + 1)
    (u v : Fin n) : G.dist u v = d u v := by
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), d a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => rw [h0]; exact Nat.zero_le _
    | @cons x y z hadj rest ih =>
      rw [Walk.length_cons]
      exact le_trans (hlip x y hadj z) (Nat.add_le_add_right ih 1)
  apply le_antisymm
  · suffices h : ∀ k (a b : Fin n), d a b = k → G.dist a b ≤ k from h (d u v) u v rfl
    intro k
    induction k with
    | zero =>
      intro a b hab
      by_cases heq : a = b
      · subst heq; simp
      · obtain ⟨w, _, hw⟩ := hstep a b heq; omega
    | succ k ih =>
      intro a b hab
      by_cases heq : a = b
      · subst heq; simp
      · obtain ⟨w, hadj, hw⟩ := hstep a b heq
        have hdw : G.dist w b ≤ k := ih w b (by omega)
        obtain ⟨p, _, hp⟩ := (hc.preconnected w b).exists_path_of_dist
        exact le_trans (dist_le (Walk.cons hadj p)) (by rw [Walk.length_cons, hp]; omega)
  · obtain ⟨p, _, hp⟩ := (hc.preconnected u v).exists_path_of_dist
    rw [← hp]
    exact hwalk p

lemma eccent_eq_of_edist {n : ℕ} {G : SimpleGraph (Fin n)}
    (d : Fin n → Fin n → ℕ) (ecc : Fin n → ℕ)
    (hedist : ∀ u v, G.edist u v = (d u v : ℕ∞))
    (hle : ∀ u v, d u v ≤ ecc u)
    (hatt : ∀ u, ∃ v, d u v = ecc u) (u : Fin n) :
    G.eccent u = (ecc u : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    rw [hedist u v]
    exact Nat.cast_le.mpr (hle u v)
  · obtain ⟨v, hv⟩ := hatt u
    calc (ecc u : ℕ∞) = (d u v : ℕ∞) := by rw [hv]
      _ = G.edist u v := (hedist u v).symm
      _ ≤ G.eccent u := edist_le_eccent

lemma ediam_eq_of_eccent {n : ℕ} {G : SimpleGraph (Fin n)}
    (ecc : Fin n → ℕ) (diamVal : ℕ)
    (hecc : ∀ u, G.eccent u = (ecc u : ℕ∞))
    (hle : ∀ u, ecc u ≤ diamVal)
    (hatt : ∃ u, ecc u = diamVal) :
    G.ediam = (diamVal : ℕ∞) := by
  apply le_antisymm
  · rw [ediam, iSup_le_iff]
    intro u
    rw [hecc u]
    exact Nat.cast_le.mpr (hle u)
  · obtain ⟨u, hu⟩ := hatt
    calc (diamVal : ℕ∞) = G.eccent u := by rw [hecc u, hu]
      _ ≤ G.ediam := eccent_le_ediam

lemma radius_eq_of_eccent {n : ℕ} {G : SimpleGraph (Fin n)}
    (ecc : Fin n → ℕ) (radVal : ℕ)
    (hecc : ∀ u, G.eccent u = (ecc u : ℕ∞))
    (hle : ∀ u, radVal ≤ ecc u)
    (hatt : ∃ u, ecc u = radVal) :
    G.radius = (radVal : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := hatt
    calc G.radius ≤ G.eccent u := radius_le_eccent
      _ = (radVal : ℕ∞) := by rw [hecc u, hu]
  · rw [radius, le_iInf_iff]
    intro u
    rw [hecc u]
    exact Nat.cast_le.mpr (hle u)

/-! ### Definition Mirrors (`isDefEq` to `Challenge`/`Solution` `SimpleGraph` helpers) -/

noncomputable def maxEccentricityVerticesMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

def IsPathCoverMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

noncomputable def pathCoverNumberMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCoverMirror G P }

/-- The singleton-vertex partition is always a valid path cover, certifying nonemptiness of `sInf`. -/
lemma exists_isPathCoverMirror {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), IsPathCoverMirror G P := by
  refine ⟨Finset.univ.image (fun v : α => ({v} : Finset α)), ?_, ?_, ?_⟩
  · intro s1 hs1 s2 hs2 hne
    obtain ⟨v1, -, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨v2, -, rfl⟩ := Finset.mem_image.mp hs2
    exact Finset.disjoint_singleton.mpr (fun hv => hne (by rw [hv]))
  · intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨{v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩, Finset.mem_singleton_self v⟩
  · intro s hs
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩

/-! ## Section 2: WOWII Conjecture 234 (`15`-Vertex Tree on `Fin 15`) -/

def parent234 : Fin 15 → Fin 15
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => 7
  | ⟨9, _⟩ => 8
  | ⟨10, _⟩ => 8
  | ⟨11, _⟩ => 10
  | ⟨12, _⟩ => 0
  | ⟨13, _⟩ => 12
  | ⟨14, _⟩ => 13
  | _ => 0

def depth234 : Fin 15 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 4
  | ⟨12, _⟩ => 1
  | ⟨13, _⟩ => 2
  | ⟨14, _⟩ => 3
  | _ => 0

def adj234 (u v : Fin 15) : Bool :=
  (u != 0 && parent234 u == v) || (v != 0 && parent234 v == u)

abbrev G234 : SimpleGraph (Fin 15) :=
  ofAdj adj234 (by decide) (by decide)

lemma G234_connected : G234.Connected :=
  connected_of_parent G234 parent234 depth234 (by decide)

abbrev dist234 : Fin 15 → Fin 15 → ℕ :=
  treeDist parent234 depth234

lemma G234_dist_eq (u v : Fin 15) : G234.dist u v = dist234 u v :=
  dist_eq_of_step_and_lip G234_connected dist234 (by decide) (by decide) (by decide) u v

lemma G234_edist_eq (u v : Fin 15) : G234.edist u v = (dist234 u v : ℕ∞) := by
  rw [← (G234_connected.preconnected u v).coe_dist_eq_edist, G234_dist_eq]

def ecc234 : Fin 15 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 5
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 7
  | ⟨10, _⟩ => 7
  | ⟨11, _⟩ => 8
  | ⟨12, _⟩ => 5
  | ⟨13, _⟩ => 6
  | ⟨14, _⟩ => 7
  | _ => 4

lemma G234_eccent_eq (u : Fin 15) : G234.eccent u = (ecc234 u : ℕ∞) :=
  eccent_eq_of_edist dist234 ecc234 G234_edist_eq (by decide) (by decide) u

lemma G234_ediam : G234.ediam = 8 :=
  ediam_eq_of_eccent ecc234 8 G234_eccent_eq (by decide) (by decide)

def B234 : Finset (Fin 15) := {4, 5, 6, 11}

def deg234 (v : Fin 15) : ℕ :=
  (Finset.univ.filter fun w => adj234 v w = true).card

def freq234 (d : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin 15 => deg234 v = d).card

def domSet234 : Finset (Fin 15) := {2, 3, 8, 10, 12, 13}

lemma G234_dom : ∀ v : Fin 15, ∃ w ∈ domSet234, G234.Adj v w := by decide

lemma domSet234_card : domSet234.card = 6 := by decide

lemma two_le_card_fin15 : 2 ≤ Fintype.card (Fin 15) := by decide

open scoped Classical in
theorem conjecture234_proof
    {td : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (htd : ∀ (G : SimpleGraph (Fin 15)) (D : Finset (Fin 15)),
      (∀ v, ∃ w ∈ D, G.Adj v w) → td G ≤ D.card) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ maxEccentricityVerticesMirror G
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemin := sInf {d | ∃ v, (∀ u, f (G.degree u) ≤ f (G.degree v)) ∧ G.degree v = d}
      (eccB : ℝ) / modemin ≤ td G := by
  intro hAll
  have h15 := hAll (Fin 15) G234 G234_connected two_le_card_fin15
  dsimp only at h15
  have hB :
      (Finset.univ.filter fun v : Fin 15 => v ∈ maxEccentricityVerticesMirror G234) = B234 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (G234.eccent v = G234.ediam) ↔ v ∈ B234
    rw [G234_eccent_eq, G234_ediam]
    have hcast : ((ecc234 v : ℕ∞) = (8 : ℕ∞)) ↔ ecc234 v = 8 := by norm_cast
    rw [hcast]
    revert v
    decide
  rw [hB] at h15
  have hf : ∀ d : ℕ, (Finset.univ.filter fun v : Fin 15 => G234.degree v = d).card = freq234 d := by
    intro d
    unfold freq234 deg234
    apply congrArg Finset.card
    ext v
    simp [degree_ofAdj_eq]
  have hdeg : ∀ v : Fin 15, G234.degree v = deg234 v := fun v => degree_ofAdj_eq adj234 _ _ v
  have hmodemin :
      sInf {d | ∃ v : Fin 15,
        (∀ u : Fin 15,
          (Finset.univ.filter fun w : Fin 15 => G234.degree w = G234.degree u).card ≤
          (Finset.univ.filter fun w : Fin 15 => G234.degree w = G234.degree v).card) ∧
        G234.degree v = d} = 1 := by
    have hset :
        {d | ∃ v : Fin 15,
          (∀ u : Fin 15,
            (Finset.univ.filter fun w : Fin 15 => G234.degree w = G234.degree u).card ≤
            (Finset.univ.filter fun w : Fin 15 => G234.degree w = G234.degree v).card) ∧
          G234.degree v = d} =
        {d | ∃ v : Fin 15, (∀ u : Fin 15, freq234 (deg234 u) ≤ freq234 (deg234 v)) ∧ deg234 v = d} := by
      ext d
      simp only [Set.mem_ofPred_eq, hf]
      simp only [hdeg]
    rw [hset]
    apply le_antisymm
    · exact Nat.sInf_le ⟨4, by decide, by decide⟩
    · apply le_csInf
      · exact ⟨1, 4, by decide, by decide⟩
      · rintro d ⟨v, -, rfl⟩
        revert v
        decide
  rw [hmodemin] at h15
  have heccB :
      7 ≤ (Finset.univ.filter fun v : Fin 15 => v ∉ B234).sup fun v =>
        sInf {d | ∃ x ∈ B234, G234.dist x v = d} := by
    have hmem14 : (14 : Fin 15) ∈ Finset.univ.filter (fun v : Fin 15 => v ∉ B234) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by decide⟩
    refine le_trans ?_ (Finset.le_sup (f := fun v => sInf {d | ∃ x ∈ B234, G234.dist x v = d}) hmem14)
    apply le_csInf
    · exact ⟨7, 4, by decide, by rw [G234_dist_eq]; decide⟩
    · rintro d ⟨x, hx, rfl⟩
      rw [G234_dist_eq]
      revert x hx
      decide
  have hdom : td G234 ≤ 6 := by
    have hle := htd G234 domSet234 G234_dom
    rw [domSet234_card] at hle
    exact hle
  have heccBR : (7 : ℝ) ≤
      (((Finset.univ.filter fun v : Fin 15 => v ∉ B234).sup fun v =>
        sInf {d | ∃ x ∈ B234, G234.dist x v = d} : ℕ) : ℝ) := Nat.cast_le.mpr heccB
  have hdomR : (td G234 : ℝ) ≤ 6 := Nat.cast_le.mpr hdom
  rw [Nat.cast_one, div_one] at h15
  linarith

/-! ## Section 3: WOWII Conjecture 248 (`16`-Vertex Girth-$6$ Unicyclic Graph on `Fin 16`) -/

/-
Vertices `0..5` form the `6`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`;
vertices `6..15` are `10` pendant leaves attached to vertex `0`.
-/
def dirEdge248 (a b : ℕ) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 0) ||
  (a == 0 && 6 ≤ b && b ≤ 15)

def adj248 (u v : Fin 16) : Bool :=
  dirEdge248 u.val v.val || dirEdge248 v.val u.val

abbrev G248 : SimpleGraph (Fin 16) :=
  ofAdj adj248 (by decide) (by decide)

def edges248 : Finset (Sym2 (Fin 16)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0),
   s(0, 6), s(0, 7), s(0, 8), s(0, 9), s(0, 10),
   s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15)}

def parent248 : Fin 16 → Fin 16
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 0
  | _ => 0

def depth248 : Fin 16 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1
  | _ => 1

lemma G248_connected : G248.Connected :=
  connected_of_parent G248 parent248 depth248 (by decide)

lemma G248_not_isAcyclic : ¬ G248.IsAcyclic := by
  intro hacyc
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  have hncard : G248.edgeSet.ncard = 16 := by
    rw [← Nat.card_coe_set_eq, natCard_edgeSet_eq G248 edges248 (by decide)]
    decide
  rw [hncard, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

def col248 : Fin 16 → Bool
  | ⟨0, _⟩ => false
  | ⟨2, _⟩ => false
  | ⟨4, _⟩ => false
  | _ => true

lemma G248_no_four_cycle :
    ∀ a b : Fin 16, G248.Adj a b →
      ∀ c : Fin 16, a ≠ c → G248.Adj b c →
        ∀ d : Fin 16, b ≠ d → G248.Adj c d → ¬ G248.Adj d a := by
  decide

lemma six_le_girth_G248 : 6 ≤ G248.girth := by
  obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr G248_not_isAcyclic
  rw [hlen]
  have hlen_ge3 : 3 ≤ w.length := hw.three_le_length
  have heven : Even w.length := (walk_even_iff_color_eq col248 (by decide) w).mpr rfl
  by_contra hlt
  obtain ⟨k, hk⟩ := heven
  have hlen4 : w.length = 4 := by omega
  cases w with
  | nil => simp at hlen4
  | @cons _ b _ e1 w1 =>
    cases w1 with
    | nil => simp at hlen4
    | @cons _ c _ e2 w2 =>
      cases w2 with
      | nil => simp at hlen4
      | @cons _ d _ e3 w3 =>
        cases w3 with
        | nil => simp at hlen4
        | @cons _ _ _ e4 w4 =>
          cases w4 with
          | @cons _ _ _ _ _ => simp at hlen4
          | nil =>
            have hnodup : ([b, c, d, a] : List (Fin 16)).Nodup := hw.support_nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
            have hbd : b ≠ d := hnodup.1.2.1
            have hac : a ≠ c := Ne.symm hnodup.2.1.2
            exact G248_no_four_cycle a b e1 c hac e2 d hbd e3 e4

def leaves248 : Finset (Fin 16) :=
  {6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

lemma leaves248_card : leaves248.card = 10 := by decide

lemma G248_leaf_adj_zero {x y : Fin 16} (hx : x ∈ leaves248) (hadj : G248.Adj x y) : y = 0 := by
  revert x y hx hadj
  decide

/-- Every pendant leaf in `leaves248` appearing on a simple path `p` must be an endpoint of `p`. -/
lemma G248_leaf_mem_path_endpoints {u v : Fin 16} (p : G248.Walk u v) (hp : p.IsPath)
    {x : Fin 16} (hx_supp : x ∈ p.support) (hxL : x ∈ leaves248) : x = u ∨ x = v := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx_supp
    exact Or.inl hx_supp
  | @cons a b c h1 q ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hx_supp
    rcases hx_supp with rfl | hxq
    · exact Or.inl rfl
    · rcases ih hp.1 hxq with rfl | rfl
      · cases q with
        | nil => exact Or.inr rfl
        | @cons _ d _ h2 r =>
          have ha0 : a = 0 := G248_leaf_adj_zero hxL h1.symm
          have hd0 : d = 0 := G248_leaf_adj_zero hxL h2
          exfalso
          apply hp.2
          rw [ha0, ← hd0, Walk.support_cons, List.mem_cons]
          exact Or.inr (Walk.start_mem_support r)
      · exact Or.inr rfl

lemma G248_path_inter_leaves_card_le_two {s : Finset (Fin 16)}
    (hs : ∃ (u v : Fin 16) (p : G248.Walk u v), p.IsPath ∧ s = p.support.toFinset) :
    (s ∩ leaves248).card ≤ 2 := by
  obtain ⟨u, v, p, hp, rfl⟩ := hs
  have hsub : p.support.toFinset ∩ leaves248 ⊆ ({u, v} : Finset (Fin 16)) := by
    intro x hx
    rw [Finset.mem_inter, List.mem_toFinset] at hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact G248_leaf_mem_path_endpoints p hp hx.1 hx.2
  exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

lemma G248_path_inter_leaves_card_le_one_of_zero_not_mem {s : Finset (Fin 16)}
    (hs : ∃ (u v : Fin 16) (p : G248.Walk u v), p.IsPath ∧ s = p.support.toFinset)
    (h0 : (0 : Fin 16) ∉ s) :
    (s ∩ leaves248).card ≤ 1 := by
  obtain ⟨u, v, p, hp, rfl⟩ := hs
  have hsub : p.support.toFinset ∩ leaves248 ⊆ ({v} : Finset (Fin 16)) := by
    intro x hx
    rw [Finset.mem_inter, List.mem_toFinset] at hx
    rw [Finset.mem_singleton]
    cases p with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact hx.1
    | @cons _ b _ h1 q =>
      rcases G248_leaf_mem_path_endpoints (Walk.cons h1 q) hp hx.1 hx.2 with rfl | hxv
      · exfalso
        have hb0 : b = 0 := G248_leaf_adj_zero hx.2 h1
        apply h0
        rw [List.mem_toFinset, Walk.support_cons, List.mem_cons, ← hb0]
        exact Or.inr (Walk.start_mem_support q)
      · exact hxv
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma nine_le_card_of_isPathCover_G248 {P : Finset (Finset (Fin 16))}
    (hP : IsPathCoverMirror G248 P) : 9 ≤ P.card := by
  obtain ⟨hdisj, hcov, hpaths⟩ := hP
  have h10 : 10 ≤ ∑ s ∈ P, (s ∩ leaves248).card := by
    have hsub : leaves248 ⊆ P.biUnion (fun s => s ∩ leaves248) := by
      intro x hxL
      have hxU : x ∈ P.biUnion id := hcov (Finset.mem_univ x)
      rw [Finset.mem_biUnion] at hxU ⊢
      obtain ⟨s, hsP, hxs⟩ := hxU
      exact ⟨s, hsP, Finset.mem_inter.mpr ⟨hxs, hxL⟩⟩
    calc 10 = leaves248.card := leaves248_card.symm
      _ ≤ (P.biUnion (fun s => s ∩ leaves248)).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ P, (s ∩ leaves248).card := Finset.card_biUnion_le
  have hsum_le : ∑ s ∈ P, (s ∩ leaves248).card ≤ P.card + 1 := by
    by_cases hex : ∃ s0 ∈ P, (0 : Fin 16) ∈ s0
    · obtain ⟨s0, hs0P, h0s0⟩ := hex
      rw [← Finset.add_sum_erase P (fun s => (s ∩ leaves248).card) hs0P]
      have hs0_le : (s0 ∩ leaves248).card ≤ 2 :=
        G248_path_inter_leaves_card_le_two (hpaths s0 hs0P)
      have herase_le : ∑ s ∈ P.erase s0, (s ∩ leaves248).card ≤ (P.erase s0).card := by
        calc ∑ s ∈ P.erase s0, (s ∩ leaves248).card
            ≤ ∑ _s ∈ P.erase s0, 1 := by
              apply Finset.sum_le_sum
              intro s hs
              have hne : s ≠ s0 := (Finset.mem_erase.mp hs).1
              have hsP : s ∈ P := (Finset.mem_erase.mp hs).2
              have h0not : (0 : Fin 16) ∉ s :=
                Finset.disjoint_right.mp (hdisj s hsP s0 hs0P hne) h0s0
              exact G248_path_inter_leaves_card_le_one_of_zero_not_mem (hpaths s hsP) h0not
          _ = (P.erase s0).card := by simp
      have hcard_erase : (P.erase s0).card + 1 = P.card := Finset.card_erase_add_one hs0P
      omega
    · push Not at hex
      calc ∑ s ∈ P, (s ∩ leaves248).card
          ≤ ∑ _s ∈ P, 1 := by
            apply Finset.sum_le_sum
            intro s hsP
            exact G248_path_inter_leaves_card_le_one_of_zero_not_mem (hpaths s hsP) (hex s hsP)
        _ = P.card := by simp
        _ ≤ P.card + 1 := Nat.le_succ _
  omega

lemma nine_le_pathCoverNumber_G248 : 9 ≤ pathCoverNumberMirror G248 := by
  unfold pathCoverNumberMirror
  apply le_csInf
  · obtain ⟨P, hP⟩ := exists_isPathCoverMirror G248
    exact ⟨P.card, P, rfl, hP⟩
  · rintro k ⟨P, rfl, hP⟩
    exact nine_le_card_of_isPathCover_G248 hP

def domSet248 : Finset (Fin 16) := {0, 1, 3, 4}

lemma G248_dom : ∀ v : Fin 16, ∃ w ∈ domSet248, G248.Adj v w := by decide

lemma domSet248_card : domSet248.card = 4 := by decide

theorem conjecture248_proof
    {td : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (htd : ∀ (G : SimpleGraph (Fin 16)) (D : Finset (Fin 16)),
      (∀ v, ∃ w ∈ D, G.Adj v w) → td G ≤ D.card) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      √(2 * (pathCoverNumberMirror G : ℝ)) ≤ td G := by
  intro hAll
  have h16 := hAll (Fin 16) G248 G248_connected six_le_girth_G248
  have hpc : (9 : ℝ) ≤ (pathCoverNumberMirror G248 : ℝ) :=
    Nat.cast_le.mpr nine_le_pathCoverNumber_G248
  have hdom : td G248 ≤ 4 := by
    have hle := htd G248 domSet248 G248_dom
    rw [domSet248_card] at hle
    exact hle
  have hdomR : (td G248 : ℝ) ≤ 4 := Nat.cast_le.mpr hdom
  have hsqrt_le : √(18 : ℝ) ≤ √(2 * (pathCoverNumberMirror G248 : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlt_sqrt : (4 : ℝ) < √(18 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ## Section 4: WOWII Conjecture 264 (`17`-Vertex Tree on `Fin 17`) -/

def parent264 : Fin 17 → Fin 17
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 7
  | ⟨9, _⟩ => 8
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => 10
  | ⟨12, _⟩ => 11
  | ⟨13, _⟩ => 11
  | ⟨14, _⟩ => 11
  | ⟨15, _⟩ => 11
  | ⟨16, _⟩ => 11
  | _ => 0

def depth264 : Fin 17 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 4
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 2
  | ⟨12, _⟩ => 3
  | ⟨13, _⟩ => 3
  | ⟨14, _⟩ => 3
  | ⟨15, _⟩ => 3
  | ⟨16, _⟩ => 3
  | _ => 0

def adj264 (u v : Fin 17) : Bool :=
  (u != 0 && parent264 u == v) || (v != 0 && parent264 v == u)

abbrev G264 : SimpleGraph (Fin 17) :=
  ofAdj adj264 (by decide) (by decide)

lemma G264_connected : G264.Connected :=
  connected_of_parent G264 parent264 depth264 (by decide)

abbrev dist264 : Fin 17 → Fin 17 → ℕ :=
  treeDist parent264 depth264

lemma G264_dist_eq (u v : Fin 17) : G264.dist u v = dist264 u v :=
  dist_eq_of_step_and_lip G264_connected dist264 (by decide) (by decide) (by decide) u v

lemma G264_edist_eq (u v : Fin 17) : G264.edist u v = (dist264 u v : ℕ∞) := by
  rw [← (G264_connected.preconnected u v).coe_dist_eq_edist, G264_dist_eq]

def ecc264 : Fin 17 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 7
  | ⟨9, _⟩ => 8
  | ⟨10, _⟩ => 5
  | ⟨11, _⟩ => 6
  | ⟨12, _⟩ => 7
  | ⟨13, _⟩ => 7
  | ⟨14, _⟩ => 7
  | ⟨15, _⟩ => 7
  | ⟨16, _⟩ => 7
  | _ => 4

lemma G264_eccent_eq (u : Fin 17) : G264.eccent u = (ecc264 u : ℕ∞) :=
  eccent_eq_of_edist dist264 ecc264 G264_edist_eq (by decide) (by decide) u

lemma G264_ediam : G264.ediam = 8 :=
  ediam_eq_of_eccent ecc264 8 G264_eccent_eq (by decide) (by decide)

lemma G264_radius : G264.radius = 4 :=
  radius_eq_of_eccent ecc264 4 G264_eccent_eq (by decide) (by decide)

def C264 : Finset (Fin 17) := {0}

def B264 : Finset (Fin 17) := {4, 5, 9}

def notC264 : Finset (Fin 17) :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}

def notB264 : Finset (Fin 17) :=
  {0, 1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16}

def distToC264 (v : Fin 17) : ℕ :=
  dist264 0 v

def distToB264 (v : Fin 17) : ℕ :=
  min (dist264 4 v) (min (dist264 5 v) (dist264 9 v))

lemma distToB264_attained (v : Fin 17) : ∃ x ∈ B264, dist264 x v = distToB264 v := by
  revert v
  decide

lemma sum_notC264_eq : (∑ v ∈ notC264, distToC264 v) = 42 := by decide

lemma sum_notB264_eq : (∑ v ∈ notB264, distToB264 v) = 62 := by decide

lemma notC264_card : notC264.card = 16 := by decide

lemma notB264_card : notB264.card = 14 := by decide

def domSet264 : Finset (Fin 17) := {2, 3, 7, 8, 10, 11}

lemma G264_dom : ∀ v : Fin 17, ∃ w ∈ domSet264, G264.Adj v w := by decide

lemma domSet264_card : domSet264.card = 6 := by decide

lemma two_le_card_fin17 : 2 ≤ Fintype.card (Fin 17) := by decide

open scoped Classical in
theorem conjecture264_proof
    {td : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (htd : ∀ (G : SimpleGraph (Fin 17)) (D : Finset (Fin 17)),
      (∀ v, ∃ w ∈ D, G.Adj v w) → td G ≤ D.card) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ maxEccentricityVerticesMirror G
      let avg : Finset α → ℝ := fun X =>
        (∑ v ∈ Finset.univ.filter (· ∉ X), (sInf {d | ∃ x ∈ X, G.dist x v = d} : ℝ)) /
          (Finset.univ.filter (· ∉ X)).card
      ⌊avg C + avg B⌋ ≤ (td G : ℤ) := by
  intro hAll
  have h17 := hAll (Fin 17) G264 G264_connected two_le_card_fin17
  dsimp only at h17
  have hC : (Finset.univ.filter fun v : Fin 17 => v ∈ G264.center) = C264 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_center_iff,
      G264_eccent_eq, G264_radius]
    have hcast : ((ecc264 v : ℕ∞) = (4 : ℕ∞)) ↔ ecc264 v = 4 := by norm_cast
    rw [hcast]
    revert v
    decide
  have hB :
      (Finset.univ.filter fun v : Fin 17 => v ∈ maxEccentricityVerticesMirror G264) = B264 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (G264.eccent v = G264.ediam) ↔ v ∈ B264
    rw [G264_eccent_eq, G264_ediam]
    have hcast : ((ecc264 v : ℕ∞) = (8 : ℕ∞)) ↔ ecc264 v = 8 := by norm_cast
    rw [hcast]
    revert v
    decide
  rw [hC, hB] at h17
  have hnotC : (Finset.univ.filter fun v : Fin 17 => v ∉ C264) = notC264 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert v
    decide
  have hnotB : (Finset.univ.filter fun v : Fin 17 => v ∉ B264) = notB264 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert v
    decide
  rw [hnotC, hnotB, notC264_card, notB264_card] at h17
  have hsInfC :
      ∀ v : Fin 17, sInf {d : ℝ | ∃ x ∈ C264, (G264.dist x v : ℝ) = d} = (distToC264 v : ℝ) := by
    intro v
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d ⟨x, -, rfl⟩
        exact Nat.cast_nonneg _
      · exact ⟨0, by decide, by rw [G264_dist_eq]; rfl⟩
    · apply le_csInf
      · exact ⟨(G264.dist 0 v : ℝ), 0, by decide, rfl⟩
      · rintro d ⟨x, hx, rfl⟩
        rw [G264_dist_eq]
        exact Nat.cast_le.mpr (by revert v x hx; decide)
  have hsInfB :
      ∀ v : Fin 17, sInf {d : ℝ | ∃ x ∈ B264, (G264.dist x v : ℝ) = d} = (distToB264 v : ℝ) := by
    intro v
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d ⟨x, -, rfl⟩
        exact Nat.cast_nonneg _
      · obtain ⟨x, hx, hxv⟩ := distToB264_attained v
        exact ⟨x, hx, by rw [G264_dist_eq, hxv]⟩
    · apply le_csInf
      · exact ⟨(G264.dist 4 v : ℝ), 4, by decide, rfl⟩
      · rintro d ⟨x, hx, rfl⟩
        rw [G264_dist_eq]
        exact Nat.cast_le.mpr (by revert v x hx; decide)
  have hsumC :
      (∑ v ∈ notC264, sInf {d : ℝ | ∃ x ∈ C264, (G264.dist x v : ℝ) = d}) = (42 : ℝ) := by
    have hcongr :
        (∑ v ∈ notC264, sInf {d : ℝ | ∃ x ∈ C264, (G264.dist x v : ℝ) = d}) =
          ∑ v ∈ notC264, (distToC264 v : ℝ) :=
      Finset.sum_congr rfl (fun v _ => hsInfC v)
    rw [hcongr, ← Nat.cast_sum, sum_notC264_eq]
    norm_num
  have hsumB :
      (∑ v ∈ notB264, sInf {d : ℝ | ∃ x ∈ B264, (G264.dist x v : ℝ) = d}) = (62 : ℝ) := by
    have hcongr :
        (∑ v ∈ notB264, sInf {d : ℝ | ∃ x ∈ B264, (G264.dist x v : ℝ) = d}) =
          ∑ v ∈ notB264, (distToB264 v : ℝ) :=
      Finset.sum_congr rfl (fun v _ => hsInfB v)
    rw [hcongr, ← Nat.cast_sum, sum_notB264_eq]
    norm_num
  rw [hsumC, hsumB] at h17
  have hfloor : ⌊(42 : ℝ) / (16 : ℕ) + (62 : ℝ) / (14 : ℕ)⌋ = (7 : ℤ) := by norm_num
  rw [hfloor] at h17
  have hdom : td G264 ≤ 6 := by
    have hle := htd G264 domSet264 G264_dom
    rw [domSet264_card] at hle
    exact hle
  omega

end WowiiProofs
