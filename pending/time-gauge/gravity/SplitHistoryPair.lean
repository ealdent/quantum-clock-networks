import SplitHistoryObservable

/-! # A single clock measurement with two families of time labels -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
namespace ThinFrame
variable {m : ℕ} {E : Fin m → ℝ} {F : TimeFrame E}

/-- Rephase without changing the quadrature weights. -/
def shift (W : ThinFrame F) (s : ℝ) : ThinFrame (F.shift s) where
  p := W.p
  nonneg := W.nonneg
  total := W.total
  support_le := W.support_le
  tight i l := by
    have ht := W.tight i l
    simp_rw [mul_assoc,phase_conj_mul] at ht ⊢
    simp_rw [TimeFrame.shift_time,phase_add]
    simp_rw [←mul_assoc _ _ (phase (E l-E i) s),←sum_mul]
    change (∑ a : Fin F.n, (W.p a:ℂ) * phase (E l-E i) (F.time a)) * _ = _
    rw [ht]
    by_cases he : i = l
    · subst l; simp
    simp [he]

@[simp] theorem shift_weight (W : ThinFrame F) (s : ℝ) (a : Fin F.n) :
    (W.shift s).p a = W.p a := rfl

/-- A single POVM containing both sets of labels. The bool is a hidden
fair branch when the observer is given only a and the gravity system. -/
def pairEffect (W : ThinFrame F) (s : ℝ) (b : Bool) (a : Fin F.n) :=
  (2:ℂ)⁻¹ • (W.shift (if b then s else 0)).effect a

theorem pair_complete (W : ThinFrame F) (s : ℝ) :
    ∑ b, ∑ a ∈ W.active, W.pairEffect s b a = 1 := by
  have h (b : Bool) : ∑ a ∈ W.active, W.pairEffect s b a =
      (2:ℂ)⁻¹ • (1 : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ)) := by
    unfold pairEffect
    rw [← Finset.smul_sum]
    exact congrArg _ ((W.shift (if b then s else 0)).active_effect_sum)
  simp only [h,Fintype.sum_bool,←add_smul]
  norm_num

theorem pair_positive (W : ThinFrame F) (s : ℝ) (b : Bool) (a : Fin F.n) :
    IsSelfAdjoint (W.pairEffect s b a) ∧
      ∀ z, 0 ≤ (⟪z,W.pairEffect s b a z⟫_ℂ).re := by
  obtain ⟨h1,h2⟩ := (W.shift (if b then s else 0)).effect_positive a
  refine ⟨IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) h1,fun z => ?_⟩
  rw [pairEffect,ContinuousLinearMap.smul_apply,inner_smul_right,←Complex.ofReal_ofNat (n:=2),
    ←Complex.ofReal_inv,Complex.re_ofReal_mul]
  exact mul_nonneg (by norm_num) (h2 z)

end ThinFrame

#print axioms ThinFrame.shift
#print axioms ThinFrame.pair_complete
#print axioms ThinFrame.pair_positive

end ADM.Split.Clock
