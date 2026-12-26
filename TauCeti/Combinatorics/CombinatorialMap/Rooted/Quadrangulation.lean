/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Quadrangulation

/-!
# Tutte's bijection between rooted planar maps and rooted planar quadrangulations

Tutte's quadrangulation of a map on a type `D` of darts is a map on `D × Bool`: its old vertices
are the vertices of the map, its new vertices are the faces of the map, and its edges are the
corners of the map. Every face of the quadrangulation has degree `4`. For finitely many darts, the
quadrangulation is planar if and only if the map is. For a finite type `D` of darts and a root
`r`, rooting the quadrangulation at `(r, true)` makes the construction a bijection from the rooted
planar maps on `D` rooted at `r` to the rooted planar quadrangulations on `D × Bool` rooted at
`(r, true)`: a planar quadrangulation is bipartite, and its two-colouring recovers the map from
the quadrangulation.

For finite types `D` and `D'` with `Nat.card D' = 2 * Nat.card D`, this gives equality between
the number of rooted planar maps on `D` and the number of rooted planar quadrangulations on `D'`,
at any roots. A planar quadrangulation on a finite type `D` with `Nat.card D = 4 * n` has `n + 2`
vertices, so there are `n + 2` times as many pointed rooted planar quadrangulations on `D` as
rooted ones. The cases of `Fin (2 * n)` and `Fin (4 * n)` rooted at `0` are recorded separately.

## Main statements

* `TauCeti.CombinatorialMap.exists_rootedClass_equiv_quadrangulation`: for a finite type `D` of
  darts and a root `r`, the rooted planar maps on `D` rooted at `r` are equivalent to the rooted
  planar quadrangulations on `D × Bool` rooted at `(r, true)`, by sending a map to its
  quadrangulation.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq`:
  for finite dart types `D` and `D'` with `Nat.card D' = 2 * Nat.card D` and any roots, the
  number of rooted planar maps on `D` equals the number of rooted planar quadrangulations on `D'`.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq_isQuadrangulation`: the case of
  `Fin (2 * n)` rooted at `0` and `Fin (4 * n)` rooted at `0`, for `n ≠ 0`.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq`: for a
  finite dart type `D` with `Nat.card D = 4 * n` and any root, the number of pointed rooted planar
  quadrangulations on `D` is `n + 2` times the number of rooted ones.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_isQuadrangulation_eq`: the case of
  `Fin (4 * n)` rooted at `0`, for `n ≠ 0`.

## References

* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249-271, §5.
* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211, §5.4.1.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*}

/-- The transport equivalence along the identity equivalence of the darts. -/
private def transportEquivRefl {P P' : CombinatorialMap D → Prop}
    (h : ∀ M, P M ↔ P' (M.transport (Equiv.refl D))) (r : D) :
    RootedClass (D := D) P r ≃ RootedClass P' r :=
  RootedClass.transportEquiv (Equiv.refl D) h r

/-- The identity transport of a rooted class is the rooted class of the same map. -/
private theorem transportEquivRefl_mk {P P' : CombinatorialMap D → Prop}
    (h : ∀ M, P M ↔ P' (M.transport (Equiv.refl D))) (r : D) (M : {M // P M}) :
    transportEquivRefl h r (RootedClass.mk r M) =
      RootedClass.mk r ⟨M.val.transport (Equiv.refl D), (h M.val).1 M.property⟩ := by
  simp only [transportEquivRefl]
  exact RootedClass.transportEquiv_mk (Equiv.refl D) h r M

/-- **Tutte's bijection between rooted planar maps and rooted planar quadrangulations.** For a
finite type `D` of darts and a root `r`, there is an equivalence from the rooted planar maps on
`D`, rooted at `r`, to the rooted planar quadrangulations on `D × Bool`, rooted at `(r, true)`.
The equivalence sends the class of a map to the class of its quadrangulation. -/
theorem exists_rootedClass_equiv_quadrangulation [Finite D] (r : D) :
    ∃ f : RootedClass (D := D) (fun M ↦ M.IsPlanar) r ≃
        RootedClass (D := D × Bool) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) (r, true),
      ∀ M hM, ∃ hQ, f (.mk r ⟨M, hM⟩) = .mk (r, true) ⟨M.quadrangulation, hQ⟩ := by
  let hPQ : ∀ M : CombinatorialMap D, M.IsPlanar →
      M.quadrangulation.IsPlanar ∧ (∀ x, M.quadrangulation.faceDegree x = 4) ∧
        ∃ c : D × Bool → Bool, (∀ x, c (M.quadrangulation.σ x) = c x) ∧
          ∀ x, c (M.quadrangulation.α x) ≠ c x :=
    fun M hM ↦ ⟨by simpa using hM, by simp, Prod.snd, by simp, by simp⟩
  let q := RootedClass.quadrangulation (P := fun M ↦ M.IsPlanar)
    (Q := fun N ↦ N.IsPlanar ∧ (∀ x, N.faceDegree x = 4) ∧
      ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x)
    (r := r) hPQ
  have hbij : Function.Bijective q :=
    RootedClass.quadrangulation_isPlanar_bijective (D := D) (r := r)
  have h : ∀ N : CombinatorialMap (D × Bool),
      (N.IsPlanar ∧ (∀ x, N.faceDegree x = 4) ∧
        ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x) ↔
        (N.transport (Equiv.refl (D × Bool))).IsPlanar ∧
          (N.transport (Equiv.refl (D × Bool))).IsQuadrangulation := by
    intro N
    simp only [transport_refl]
    constructor
    · rintro ⟨hN, h4, -⟩
      exact ⟨hN, isQuadrangulation_iff.2 h4⟩
    · rintro ⟨hN, hQ⟩
      exact ⟨hN, fun x ↦ hQ.faceDegree_eq x,
        (isBipartite_iff_exists_dart_coloring (M := N)).1
          (hN.isBipartite_of_isQuadrangulation hQ)⟩
  let htrans : RootedClass (D := D × Bool)
        (fun N ↦ N.IsPlanar ∧ (∀ x, N.faceDegree x = 4) ∧
          ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x) (r, true) ≃
      RootedClass (D := D × Bool) (fun N ↦ N.IsPlanar ∧ N.IsQuadrangulation) (r, true) :=
    transportEquivRefl h (r, true)
  let f := (Equiv.ofBijective q hbij).trans htrans
  refine ⟨f, fun M hM ↦
    ⟨⟨by simpa using hM, isQuadrangulation_quadrangulation (M := M)⟩, ?_⟩⟩
  dsimp only [f]
  rw [Equiv.trans_apply, Equiv.coe_ofBijective]
  dsimp only [q]
  rw [RootedClass.quadrangulation_mk]
  dsimp only [htrans]
  rw [transportEquivRefl_mk]
  simp [transport_refl]

/-- For finite dart types `D` and `D'` with `Nat.card D' = 2 * Nat.card D`, the number of rooted
planar maps on `D` equals the number of rooted planar quadrangulations on `D'`, at any roots. -/
theorem natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq {D' : Type*}
    [Finite D] [Finite D'] (hD : Nat.card D' = 2 * Nat.card D) (r : D) (r' : D') :
    Nat.card (RootedClass (D := D) (fun M ↦ M.IsPlanar) r) =
      Nat.card (RootedClass (D := D') (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r') := by
  classical
  obtain ⟨f, -⟩ := exists_rootedClass_equiv_quadrangulation (D := D) (r := r)
  rw [Nat.card_congr f]
  have hcard : Nat.card (D × Bool) = Nat.card D' := by
    have hbool : Nat.card Bool = 2 := by simp
    rw [Nat.card_prod, hbool, mul_comm, ← hD]
  obtain ⟨e₀⟩ := (Finite.card_eq (α := D × Bool) (β := D')).1 hcard
  let e := e₀.setValue (r, true) r'
  have he : e (r, true) = r' := Equiv.setValue_eq e₀ (r, true) r'
  have hQ : ∀ M : CombinatorialMap (D × Bool),
      (M.IsPlanar ∧ M.IsQuadrangulation) ↔
        ((M.transport e).IsPlanar ∧ (M.transport e).IsQuadrangulation) := by
    intro M
    rw [isPlanar_transport_iff, isQuadrangulation_transport_iff]
  rw [← he]
  exact Nat.card_congr (RootedClass.transportEquiv e hQ (r, true))

/-- For `n ≠ 0`, there are as many rooted planar maps on `Fin (2 * n)` as rooted planar
quadrangulations on `Fin (4 * n)`, both rooted at `0`. -/
theorem natCard_rootedClass_isPlanar_eq_isQuadrangulation (n : ℕ) [NeZero n] :
    Nat.card (RootedClass (D := Fin (2 * n)) (fun M ↦ M.IsPlanar) 0) =
    Nat.card (RootedClass (D := Fin (4 * n)) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  have hD : Nat.card (Fin (4 * n)) = 2 * Nat.card (Fin (2 * n)) := by
    rw [Nat.card_fin, Nat.card_fin]
    omega
  exact natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq hD 0 0

/-- **The number of pointed rooted planar quadrangulations.** For a finite dart type `D` with
`Nat.card D = 4 * n` and a root `r`, there are `n + 2` times as many pointed rooted planar
quadrangulations on `D` rooted at `r` as rooted ones. -/
theorem natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq [Finite D] {n : ℕ}
    (hD : Nat.card D = 4 * n) (r : D) :
    Nat.card (PointedRootedClass (D := D)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r) =
      (n + 2) * Nat.card (RootedClass (D := D)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r) := by
  refine natCard_pointedRootedClass_of_vertexCount_eq (v := n + 2)
    (fun _ hM ↦ hM.1.isConnected) fun M hM ↦ ?_
  have hE := M.two_mul_edgeCount
  rw [hD] at hE
  have hQ := hM.2.edgeCount_eq
  have hV := hM.1.vertexCount_eq_of_isQuadrangulation hM.2
  omega

/-- **The number of pointed rooted planar quadrangulations.** For `n ≠ 0`, every rooted planar
quadrangulation on `Fin (4 * n)` has `n + 2` vertices, so there are `n + 2` times as many pointed
rooted planar quadrangulations on `Fin (4 * n)` rooted at `0` as rooted ones. -/
theorem natCard_pointedRootedClass_isQuadrangulation_eq (n : ℕ) [NeZero n] :
    Nat.card (PointedRootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) =
      (n + 2) * Nat.card (RootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  have hD : Nat.card (Fin (4 * n)) = 4 * n := Nat.card_fin _
  exact natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq (n := n) hD 0

end CombinatorialMap

end TauCeti
