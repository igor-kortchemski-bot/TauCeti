/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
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

For `n ≠ 0`, on the standard dart types, this gives equality between the number of rooted planar
maps with `n` edges and the number of rooted planar quadrangulations with `n` faces. A planar
quadrangulation with `n` faces has `n + 2` vertices, so for `n ≠ 0` there are `n + 2` times as
many pointed rooted planar quadrangulations with `n` faces as rooted ones.

## Main statements

* `TauCeti.CombinatorialMap.exists_rootedClass_equiv_quadrangulation`: for a finite type `D` of
  darts and a root `r`, the rooted planar maps on `D` rooted at `r` are equivalent to the rooted
  planar quadrangulations on `D × Bool` rooted at `(r, true)`, by sending a map to its
  quadrangulation.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq`: for `n ≠ 0`, there are as many
  rooted planar maps with `n` edges as rooted planar quadrangulations with `n` faces.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_isQuadrangulation_eq`: for `n ≠ 0`, there
  are `n + 2` times as many pointed rooted planar quadrangulations with `n` faces as rooted ones.

## References

* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249-271, §5.
* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211, §5.4.1.
-/

open Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*}

/-- **Tutte's bijection between rooted planar maps and rooted planar quadrangulations.** For a
finite type `D` of darts and a root `r`, there is an equivalence from the rooted planar maps on
`D`, rooted at `r`, to the rooted planar quadrangulations on `D × Bool`, rooted at `(r, true)`.
The equivalence sends the class of a map to the class of its quadrangulation. -/
theorem exists_rootedClass_equiv_quadrangulation [Finite D] (r : D) :
    ∃ f : RootedClass (D := D) (fun M ↦ M.IsPlanar) r ≃
        RootedClass (D := D × Bool) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) (r, true),
      ∀ M hM, ∃ hQ, f (.mk r ⟨M, hM⟩) = .mk (r, true) ⟨M.quadrangulation, hQ⟩ := by
  let hPQ : ∀ M : CombinatorialMap D, M.IsPlanar →
      M.quadrangulation.IsPlanar ∧ M.quadrangulation.IsQuadrangulation :=
    fun M hM ↦ ⟨by simpa using hM, isQuadrangulation_iff.2 fun x ↦
      faceDegree_quadrangulation M x⟩
  have hinj : Injective (RootedClass.quadrangulation (P := fun M ↦ M.IsPlanar)
      (Q := fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) (r := r) hPQ) :=
    RootedClass.quadrangulation_injective (fun _ hM ↦ hM.isConnected) hPQ
  have hsurj : Surjective (RootedClass.quadrangulation (P := fun M ↦ M.IsPlanar)
      (Q := fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) (r := r) hPQ) :=
    RootedClass.quadrangulation_surjective hPQ
      (fun N hN ↦ ⟨fun x ↦ hN.2.faceDegree_eq x,
        (isBipartite_iff_exists_dart_coloring (M := N)).1
          (hN.1.isBipartite_of_isQuadrangulation hN.2)⟩)
      (fun _ _ _ h ↦ by simpa using h.1)
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun M hM ↦ ⟨hPQ M hM, ?_⟩⟩
  exact RootedClass.quadrangulation_mk hPQ ⟨M, hM⟩

/-- The bijection between the darts `(d, b)` of a quadrangulation and the darts of `Fin (4 * n)`
that sends `(d, true)` to `2 * d` and `(d, false)` to `2 * d + 1`, and hence sends the root
`(0, true)` to `0`. -/
private def dartEquiv (n : ℕ) :
    Fin (2 * n) × Bool ≃ Fin (4 * n) :=
  (((Equiv.refl (Fin (2 * n))).prodCongr
    (finTwoEquiv.symm.trans (Equiv.swap (0 : Fin 2) 1))).trans finProdFinEquiv).trans
    (finCongr (by omega))

/-- The darts equivalence sends the root `(0, true)` to `0`. -/
private theorem dartEquiv_zero (n : ℕ) [NeZero n] : dartEquiv n (0, true) = 0 := by
  rw [dartEquiv]
  simp [Equiv.prodCongr_apply, finProdFinEquiv, finTwoEquiv]

/-- **The number of rooted planar maps with `n` edges is the number of rooted planar
quadrangulations with `n` faces.** For `n ≠ 0`, the quadrangulation of a map on `Fin (2 * n)`
has `Fin (4 * n)` darts after transporting along `dartEquiv`. -/
theorem natCard_rootedClass_isPlanar_eq {n : ℕ} [NeZero n] :
    Nat.card (RootedClass (D := Fin (2 * n)) (fun M ↦ M.IsPlanar) 0) =
    Nat.card (RootedClass (D := Fin (4 * n)) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  obtain ⟨f, -⟩ := exists_rootedClass_equiv_quadrangulation (D := Fin (2 * n)) (r := 0)
  rw [Nat.card_congr f]
  have hQ : ∀ M : CombinatorialMap (Fin (2 * n) × Bool),
      (M.IsPlanar ∧ M.IsQuadrangulation) ↔
        ((M.transport (dartEquiv n)).IsPlanar ∧
          (M.transport (dartEquiv n)).IsQuadrangulation) := by
    intro M
    rw [isPlanar_transport_iff, isQuadrangulation_transport_iff]
  rw [← dartEquiv_zero n]
  exact Nat.card_congr (RootedClass.transportEquiv (dartEquiv n) hQ (0, true))

/-- **The number of pointed rooted planar quadrangulations.** For `n ≠ 0`, every rooted planar
quadrangulation with `n` faces has `n + 2` vertices, so there are `n + 2` times as many pointed
rooted planar quadrangulations with `n` faces as rooted ones. -/
theorem natCard_pointedRootedClass_isQuadrangulation_eq {n : ℕ} [NeZero n] :
    Nat.card (PointedRootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) =
      (n + 2) * Nat.card (RootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  refine natCard_pointedRootedClass_of_vertexCount_eq (v := n + 2)
    (fun _ hM ↦ hM.1.isConnected) fun M hM ↦ ?_
  have hE := M.two_mul_edgeCount
  rw [Nat.card_fin] at hE
  have hF := M.mul_faceCount_eq_two_mul_edgeCount fun d ↦ hM.2.faceDegree_eq d
  have hV := hM.1.vertexCount_eq_of_isQuadrangulation hM.2
  omega

end CombinatorialMap

end TauCeti
