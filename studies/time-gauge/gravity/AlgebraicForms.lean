import AlgebraicDual
import ShiftSymmetry

/-! # No nonzero pairing can give all normals the prescribed adjoints

No positivity is used. Even the two families of normals being paired
can differ, provided their commutators have the same local realization.
Both sides of the pairing are decomposed with the same windows. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ FieldTest
open scoped InnerProductSpace
set_option maxHeartbeats 1170000
set_option synthInstance.maxHeartbeats 230000

variable {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)

theorem simultaneous_at {N : R} (hn : N ≠ 0)
    (h : ∀ B : R, 0 < avg ((N*B)^2) → ∀ p q, Clear B p → Clear B q → F p q = 0) : F = 0 := by
  apply LinearMap.ext
  intro p
  apply LinearMap.ext
  intro q
  obtain ⟨d,hp⟩ := cover p
  obtain ⟨e,hq⟩ := cover q
  obtain ⟨B,b,hb,hj,hu⟩ := weighted_windows (d+e) hn
  change p ∈ LinearMap.ker (F.flip q)
  apply hp _ B b hb hj
  intro s hs r hr
  change q ∈ LinearMap.ker (F r)
  apply hq _ B b hb hj
  intro t ht w hw
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s ∪ t := by
    by_contra! H
    have ha := Finset.card_union_le s t
    rw [show s ∪ t = Finset.univ from Finset.eq_univ_of_forall H,
      Finset.card_univ,Fintype.card_fin] at ha
    omega
  rw [Finset.mem_union,not_or] at hi
  exact h _ (hu i) r w (hr i hi.1) (hw i hi.2)

theorem simultaneous
    (h : ∀ B : R, 0 < avg (B^2) → ∀ p q, Clear B p → Clear B q → F p q = 0) : F = 0 := by
  apply simultaneous_at F (N := 1) one_ne_zero
  simpa only [one_mul] using h

theorem annihilates_form
    (h : ∀ N M p, S N M p = 0 → ∀ r, F p (S N M r) = 0) : F = 0 := by
  apply simultaneous F
  intro B hb p q hp hq
  exact free_mem B q hq.free hb (LinearMap.ker (F p)) (h _ _ p hp.free.1) (h _ _ p hp.free.2)

variable {A C : R → Module.End ℂ Wave}

theorem adjoint_pair_zero (ha : Brackets A) (hc : Brackets C)
    (hs : ∀ N p q, F (A N p) q = F p (C N q)) : F = 0 := by
  apply annihilates_form F
  intro N M p hp r
  have e : F p (br (C N) (C M) r) = F (br (A M) (A N) p) r := by
    rw [br_apply,map_sub,← hs,← hs,← hs,← hs,br_apply,map_sub,LinearMap.sub_apply]
  have k : br (A M) (A N) p = 0 := by
    have t := LinearMap.congr_fun (ha N M) p
    rw [br_apply,LinearMap.smul_apply,hp,smul_zero] at t
    exact sub_eq_zero.mpr (sub_eq_zero.mp t).symm
  rw [k,map_zero,LinearMap.zero_apply,hc N M,LinearMap.smul_apply,map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left Complex.I_ne_zero

theorem no_form (u : Interaction) (Λ : ℝ)
    (hs : ∀ N p q, F (H u Λ N p) q = F p (H u Λ N q)) : F = 0 :=
  adjoint_pair_zero F (brackets_ADM u Λ) (brackets_ADM u Λ) hs

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (j : Wave →ₗ[ℂ] K)

theorem Brackets.all_null (ha : Brackets A) (hs : ∀ N, formSymmetric j (A N)) : j = 0 := by
  let F : Wave →ₛₗ[starRingEnd ℂ] Wave →ₗ[ℂ] ℂ :=
    { toFun := fun p =>
        { toFun := fun q => ⟪j p,j q⟫_ℂ
          map_add' := fun x y => by rw [map_add,inner_add_right]
          map_smul' := fun c x => by rw [map_smul,inner_smul_right,RingHom.id_apply,smul_eq_mul] }
      map_add' := fun x y => by
        apply LinearMap.ext
        intro q
        exact (congrArg (fun r => ⟪r,j q⟫_ℂ) (j.map_add x y)).trans (inner_add_left _ _ _)
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro q
        exact (congrArg (fun r => ⟪r,j q⟫_ℂ) (j.map_smul c x)).trans (inner_smul_left _ _ _) }
  have e := adjoint_pair_zero F ha ha hs
  apply LinearMap.ext
  intro p
  change j p = 0
  suffices ⟪j p,j p⟫_ℂ = 0 from inner_self_eq_zero.mp this
  change F p p = 0
  rw [e]
  rfl

theorem no_symmetric (u : Interaction) (Λ : ℝ)
    (hs : ∀ N, formSymmetric j (H u Λ N)) : j = 0 :=
  (brackets_ADM u Λ).all_null j hs

#print axioms simultaneous_at
#print axioms simultaneous
#print axioms annihilates_form
#print axioms adjoint_pair_zero
#print axioms no_form
#print axioms Brackets.all_null
#print axioms no_symmetric
end ADM.Quantum.Algebraic
