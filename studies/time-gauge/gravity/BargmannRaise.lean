import BargmannAlgebra

/-! # Isometric zero extension to a larger finite set of modes -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable {κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def extendZero (e : ι ↪ κ) : (ι → ℂ) →ₗᵢ[ℝ] (κ → ℂ) where
  toFun z := Function.extend e z 0
  map_add' v w := by
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      simp only [e.injective.extend_apply,Pi.add_apply]
    · simp only [Pi.add_apply,Function.extend_apply' _ _ _ hj,Pi.zero_apply,zero_add]
  map_smul' b v := by
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      simp only [e.injective.extend_apply,Pi.smul_apply,RingHom.id_apply]
    · simp only [Pi.smul_apply,Function.extend_apply' _ _ _ hj,Pi.zero_apply,smul_zero]
  norm_map' v := by
    change ‖Function.extend e v (0 : κ → ℂ)‖ = ‖v‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
      intro j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact norm_le_pi_norm v i
      · rw [Function.extend_apply' _ _ _ hj,Pi.zero_apply,norm_zero]
        exact norm_nonneg _
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact (e.injective.extend_apply v 0 i) ▸ norm_le_pi_norm (Function.extend e v 0) (e i)

def raiseIso (e : ι ↪ κ) : Phase ι →ₗᵢ[ℝ] Phase κ where
  toFun x := (x.1, extendZero e x.2)
  map_add' v w := by simp [map_add]
  map_smul' b v := by simp [map_smul]
  norm_map' v := by simp [Prod.norm_def]

def raise (e : ι ↪ κ) : Phase ι →L[ℝ] Phase κ := (raiseIso e).toContinuousLinearMap

theorem raise_isometry (e : ι ↪ κ) : Isometry (raise e) := (raiseIso e).isometry

@[simp] theorem raise_norm (e : ι ↪ κ) (x : Phase ι) : ‖raise e x‖ = ‖x‖ :=
  (raiseIso e).norm_map x

theorem raise_apply (e : ι ↪ κ) (x : Phase ι) :
    raise e x = (x.1,Function.extend e x.2 0) := rfl

@[simp] theorem raise_fst (e : ι ↪ κ) (x : Phase ι) : (raise e x).1 = x.1 := rfl

@[simp] theorem raise_image (e : ι ↪ κ) (x : Phase ι) (i : ι) :
    (raise e x).2 (e i) = x.2 i := e.injective.extend_apply x.2 _ _

theorem raise_outside (e : ι ↪ κ) (x : Phase ι) {j : κ} (hj : j ∉ Set.range e) :
    (raise e x).2 j = 0 := Function.extend_apply' (f := e) x.2 (0 : κ → ℂ) j hj

@[simp] theorem raise_origin (e : ι ↪ κ) (s : ℝ) :
    raise e (origin s) = origin s := by
  change (s,extendZero e 0) = (s,0)
  rw [map_zero]

@[simp] theorem raise_refl (x : Phase ι) : raise (Function.Embedding.refl ι) x = x := by
  refine Prod.ext rfl ?_
  exact funext fun i => raise_image _ _ i

theorem raise_trans (e : ι ↪ κ) (d : κ ↪ τ) (x : Phase ι) :
    raise (e.trans d) x = raise d (raise e x) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j ∈ Set.range d
  · obtain ⟨k,rfl⟩ := h
    rw [raise_image]
    by_cases h' : k ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h'
      exact (raise_image (e.trans d) x i).trans (raise_image e x i).symm
    · rw [raise_outside e x h',raise_outside]
      rintro ⟨i,hi⟩
      exact h' ⟨i,d.injective hi⟩
  · rw [raise_outside d _ h,raise_outside]
    rintro ⟨i,rfl⟩
    exact h ⟨e i,rfl⟩

theorem raise_axis [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) (i : ι) (b : ℂ) :
    raise e (0,Pi.single i b) = (0,Pi.single (e i) b) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    rw [raise_image]
    simp only [Pi.single_apply,e.injective.eq_iff]
  · rw [raise_outside _ _ h]
    exact (Pi.single_eq_of_ne (M:=fun _ : κ => ℂ) (show j ≠ e i from fun he => h ⟨i,he.symm⟩) b).symm

#print axioms raise_isometry
#print axioms raise_trans
#print axioms raise_axis
end ADM.Quantum.Bargmann
