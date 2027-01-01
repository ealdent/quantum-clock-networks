import TorusCanonicalAutonomousGroup
/-! # Finite controls and joint readout as one bounded physical measurement -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι F J : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {B : ι → F →L[ℂ] F}
open scoped Classical

/-- Select the observed control label and an outcome without a separate
conditional preparation. -/
def select (B : ι → F →L[ℂ] F) (j : ι) : Deck ι F →L[ℂ] Deck ι F :=
  stack fun i => if i = j then B i else 0

theorem select_yes (j : ι) (x : Deck ι F) : select B j x j = B j (x j) := by
  rw [select,stack_at,if_pos rfl]

theorem select_no {i j : ι} (hne : i ≠ j) (x : Deck ι F) : select B j x i = 0 := by
  rw [select,stack_at,if_neg hne]
  rfl

theorem select_self [CompleteSpace F] (h : ∀ i, IsSelfAdjoint (B i)) (j : ι) :
    IsSelfAdjoint (select B j) := by
  refine stack_self fun i => ?_
  split
  · exact h i
  exact IsSelfAdjoint.zero _

theorem select_commute {D : ι → F →L[ℂ] F} (h : ∀ i, Commute (B i) (D i)) (j : ι) :
    Commute (select B j) (stack D) := by
  refine stack_commute fun i => ?_
  split
  · exact h i
  exact Commute.zero_left _

theorem select_inner (j : ι) (x : Deck ι F) :
    (⟪x,select B j x⟫_ℂ).re = (⟪x j,B j (x j)⟫_ℂ).re := by
  rw [PiLp.inner_apply,Complex.re_sum,Finset.sum_eq_single j]
  · rw [select_yes]
  · intro i _ hne
    rw [select_no hne,inner_zero_right,Complex.zero_re]
  simp

theorem select_cloud (j : ι) (z : ι → ℂ) (x : ι → F) :
    (⟪cloud z x,select B j (cloud z x)⟫_ℂ).re = ‖z j‖^2 * (⟪x j,B j (x j)⟫_ℂ).re := by
  rw [select_inner,cloud_at,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem select_total [Fintype J] (T : ι → J → F →L[ℂ] F) (x : Deck ι F)
    (h : ∀ i, (∑ j, T i j) (x i) = x i) :
    (∑ p : ι × J, select (fun i => T i p.2) p.1) x = x := by
  refine PiLp.ext fun i => ?_
  let P := PiLp.proj 2 (𝕜:=ℂ) (fun _ : ι => F) i
  rw [Fintype.sum_prod_type, ContinuousLinearMap.sum_apply]
  change P (∑ j, (∑ k, select (fun d => T d k) j) x) = x i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.sum_apply,map_sum]
    refine Eq.trans ?_ (h i)
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => select_yes _ _
  · intro j _ hne
    rw [ContinuousLinearMap.sum_apply,map_sum]
    exact Finset.sum_eq_zero fun _ _ => select_no (Ne.symm hne) _
  simp

theorem stack_run [CompleteSpace F] (h : ∀ i, IsSelfAdjoint (B i))
    (z : ι → ℂ) (x : ι → F) (t : ℝ) :
    bend (stack B) (stack_self h) t (cloud z x) =
      cloud z (fun i => bend (B i) (h i) t (x i)) := by
  refine PiLp.ext fun i => ?_
  rw [bend_at h,cloud_at,cloud_at,map_smul]

#print axioms select_yes
#print axioms select_no
#print axioms select_self
#print axioms select_commute
#print axioms select_inner
#print axioms select_cloud
#print axioms select_total
#print axioms stack_run

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
