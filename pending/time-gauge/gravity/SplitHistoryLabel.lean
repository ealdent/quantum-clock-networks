import SplitHistoryPair

/-! # Distinguishing two relative times with and without a retained label -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}


/-- Yes/no test against a unit vector. -/
def hit (v : H) : H →ₗ[ℂ] H := (innerSL ℂ v).toLinearMap.smulRight v

theorem hit_prob (v x : H) :
    ⟪x,hit v x⟫_ℂ = ((‖⟪v,x⟫_ℂ‖^2:ℝ):ℂ) := by
  change ⟪x,⟪v,x⟫_ℂ • v⟫_ℂ = _
  rw [inner_smul_right,←inner_conj_symm x v,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem hit_effect {v : H} (hv : ‖v‖ = 1) (x : H) :
    0 ≤ (⟪x,hit v x⟫_ℂ).re ∧ (⟪x,hit v x⟫_ℂ).re ≤ ‖x‖^2 := by
  rw [hit_prob,Complex.ofReal_re]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul])) _⟩

namespace Device
variable (D : Device A) {F : TimeFrame D.E} (W : ThinFrame F)

/-- Joint probability for one hidden branch and a successful comparison.
The test v is allowed to depend on the retained label only. -/
def yes (s : ℝ) (x : H) (v : Fin F.n → H) (a : Fin F.n) : ℝ :=
  (⟪D.encode x,D.observe ((W.shift s).tick a) (hit (v a)) (D.encode x)⟫_ℂ).re / 2

theorem yes_probability (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) (x : H) (v : Fin F.n → H) (a : Fin F.n) :
    D.yes W s x v a = W.p a * ‖⟪v a,U (F.time a + s) x⟫_ℂ‖^2 / 2 := by
  rw [yes,D.tick_pair _ hs hu,hit_prob,ThinFrame.shift_weight,TimeFrame.shift_time,
    ←Complex.ofReal_mul,Complex.ofReal_re]

theorem branch_weight (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) {x : H} (hx : ‖x‖ = 1) (a : Fin F.n) :
    (⟪D.encode x,D.observe ((W.shift s).tick a) LinearMap.id (D.encode x)⟫_ℂ).re / 2 =
      W.p a / 2 := by
  rw [D.tick_pair _ hs hu,LinearMap.id_apply,inner_self_eq_norm_sq_to_K,
    Recovery.unitary_norm hu.law,hx,RCLike.ofReal_one,one_pow,mul_one,
    Complex.ofReal_re,ThinFrame.shift_weight]

/-- Without the label, every fixed rank-one comparison gives identical
statistics in the two branches. -/
theorem blind (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) (x y : H) :
    ∑ a, D.yes W s x (fun _ => y) a = ‖slice (D.encode x) y‖^2 / 2 := by
  rw [←D.average hu (W.shift s),Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [D.yes_probability W hs hu,ThinFrame.shift_weight,TimeFrame.shift_time,norm_inner_symm]

/-- With a retained label the time origin cancels for every term. -/
theorem with_label (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) (x : H) :
    ∑ a, D.yes W s x (fun a => U (F.time a) x) a = ‖⟪x,U s x⟫_ℂ‖^2 / 2 := by
  simp_rw [D.yes_probability W hs hu,hu.law.add,ContinuousLinearMap.mul_apply,hu.law.inner]
  rw [←Finset.sum_div,←Finset.sum_mul,W.total,one_mul]

end Device

#print axioms hit_prob
#print axioms hit_effect
#print axioms Device.yes_probability
#print axioms Device.branch_weight
#print axioms Device.blind
#print axioms Device.with_label

end ADM.Split.Clock
