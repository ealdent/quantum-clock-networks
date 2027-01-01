import SliceAdmissibleEmbedBase

/-! # The actual closed embedding on the two deck quotients -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

theorem Equivariant.integer (ha : Equivariant δ A) (i : Fin 3) (x : X) (m : ℤ) :
    A (x + m • step i) = A x + m • δ i := by
  have hn (x : X) (k : ℕ) : A (x + k • step i) = A x + k • δ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [succ_nsmul,← add_assoc,ha i,ih]
  cases m with
  | ofNat k => simpa using hn x k
  | negSucc k =>
    have h := hn (x - (k+1) • step i) (k+1)
    rw [sub_add_cancel] at h
    simpa only [negSucc_zsmul,← sub_eq_add_neg] using (eq_sub_of_add_eq h.symm)

theorem Equivariant.lattice (ha : Equivariant δ A) (x : X) (n : Fin 3 → ℤ) :
    A (x + ∑ i, n i • step i) = A x + ∑ i, n i • δ i := by
  simp only [Fin.sum_univ_three,← add_assoc,ha.integer]

theorem EU.deck_iff (ha : A ∈ EU F δ) (x y : X) (n : Fin 3 → ℤ) :
    A y = A x + ∑ i, n i • δ i ↔ y = x + ∑ i, n i • step i := by
  rw [← ha.1.2.1.lattice x n]
  exact ha.2.injective.eq_iff

/-- The equivalence relation of translating by arbitrary integer periods. -/
def periods {G : Type} [AddCommGroup G] (d : Fin 3 → G) : Setoid G where
  r x y := ∃ n : Fin 3 → ℤ, y = x + ∑ i, n i • d i
  iseqv := by
    constructor
    · exact fun x => ⟨0,by simp⟩
    · rintro x y ⟨n,rfl⟩
      exact ⟨-n,by simp [Finset.sum_neg_distrib]⟩
    · rintro x y z ⟨m,rfl⟩ ⟨n,rfl⟩
      exact ⟨m+n,by simp [add_smul, Finset.sum_add_distrib,add_assoc]⟩

abbrev SpatialTorus := Quotient (periods step)
abbrev Ambient (δ : Deck) := Quotient (periods δ)

/-- The quotient map uses the same integer triple in both covers. -/
def EU.descend (ha : A ∈ EU F δ) : SpatialTorus → Ambient δ :=
  Quotient.map' A (by
    rintro x y ⟨n,h⟩
    exact ⟨n,(EU.deck_iff ha x y n).mpr h⟩)

theorem EU.descend_mk (ha : A ∈ EU F δ) (x : X) :
    EU.descend ha (Quotient.mk (periods step) x) = Quotient.mk (periods δ) (A x) := rfl

theorem EU.descend_injective (ha : A ∈ EU F δ) : Function.Injective (EU.descend ha) := by
  intro p q
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      intro h
      rw [EU.descend_mk,EU.descend_mk] at h
      obtain ⟨n,hn⟩ := Quotient.exact h
      exact Quotient.sound ⟨n,(EU.deck_iff ha x y n).mp hn⟩

/-- Equivariance makes the image of every saturated set saturated. -/
theorem EU.saturation (ha : A ∈ EU F δ) (C : Set SpatialTorus) :
    (Quotient.mk (periods δ)) ⁻¹' (EU.descend ha '' C) =
      A '' ((Quotient.mk (periods step)) ⁻¹' C) := by
  ext v
  constructor
  · rintro ⟨p,hp,he⟩
    induction p using Quotient.inductionOn with
    | _ x =>
      rw [EU.descend_mk] at he
      obtain ⟨n,hn⟩ := Quotient.exact he
      refine ⟨x + ∑ i, n i • step i,?_,(ha.1.2.1.lattice x n).trans hn.symm⟩
      have heq : Quotient.mk (periods step) x =
          Quotient.mk (periods step) (x + ∑ i, n i • step i) :=
        Quotient.sound ⟨n,rfl⟩
      rw [Set.mem_preimage,← heq]
      exact hp
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx,EU.descend_mk ha x⟩

/-- Closedness descends through the quotient topology without assuming a
choice of fundamental domain or a separate Hausdorff assumption. -/
theorem EU.quotient_closedEmbedding (ha : A ∈ EU F δ) :
    Topology.IsClosedEmbedding (EU.descend ha) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (ha.1.1.continuous.quotient_map' _) (EU.descend_injective ha) ?_
  intro C hC
  apply (isQuotientMap_quotient_mk' (s:=periods δ)).isClosed_preimage.mp
  rw [show (@Quotient.mk' V (periods δ)) = Quotient.mk (periods δ) from rfl,EU.saturation]
  exact (EU.closedEmbedding ha).isClosedMap _ (hC.preimage continuous_quotient_mk')

#print axioms EU.deck_iff
#print axioms EU.descend_injective
#print axioms EU.quotient_closedEmbedding
end ADM.Slice.LocalAction.Torus
