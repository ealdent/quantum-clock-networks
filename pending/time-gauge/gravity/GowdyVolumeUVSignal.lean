import GowdyVolumeUVResponse

/-! # Extracting the reciprocal phase by cancelling the response denominator -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


open VolumeUVDirect (direct direct_ae direct_symm)

/-- Reciprocal momentum. The assignment at k = 0 is immaterial in L². -/
def twist (p k : ℝ) : Op Radiation :=
  phased (p/k) (LinearIsometryEquiv.refl ℂ Radiation)

theorem twist_apply (p k : ℝ) (x : Radiation) : twist p k x = phase (p/k) • x := rfl

theorem twist_cont (p : ℝ) : VolumeUVDirect.Regular (twist p) := by
  intro k hk x
  simp only [twist_apply]
  exact (phase_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hk)).smul
    continuousAt_const

def signal (p : ℝ) : Op State := direct (twist p) (twist_cont p)

theorem signal_ae (p : ℝ) (x : State) :
    ∀ᵐ k : ℝ, signal p x k = phase (p/k) • x k :=
  direct_ae (twist_cont p) x

theorem signal_neg (p : ℝ) (x : State) :
    signal (-p) (signal p x) = x := by
  apply Lp.ext
  filter_upwards [signal_ae (-p) (signal p x),signal_ae p x] with k h g
  rw [h,g,smul_smul,neg_div,← phase_add,neg_add_cancel,phase_zero,one_smul]

theorem signal_inner (p : ℝ) (x y : State) :
    ⟪x,signal p y⟫_ℂ = ∫ k : ℝ, phase (p/k) * ⟪x k,y k⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [signal_ae p y] with k h
  rw [h,inner_smul_right]

def divisor (p : ℝ) (x : State) := (2:ℂ) • x - signal p x

theorem divisor_ae (p : ℝ) (x : State) :
    ∀ᵐ k : ℝ, divisor p x k = (2 - phase (p/k)) • x k := by
  filter_upwards [signal_ae p x,Lp.coeFn_smul (2:ℂ) x,
    Lp.coeFn_sub ((2:ℂ) • x) (signal p x)] with k h g l
  simp only [divisor,l,Pi.sub_apply,g,Pi.smul_apply,h,sub_smul]

theorem divisor_ne (p k : ℝ) : (2:ℂ) - phase (p/k) ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [phase_norm] at he
  norm_num at he

theorem divisor_flip (p : ℝ) (x y : State) :
    ⟪divisor (-p) x,y⟫_ℂ = ⟪x,divisor p y⟫_ℂ := by
  simp only [divisor,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,map_ofNat]
  rw [← (signal (-p)).inner_map_map x (signal p y),signal_neg]

theorem divisor_conj (p k : ℝ) : conj (2 - phase ((-p)/k)) = 2 - phase (p/k) := by
  rw [map_sub,map_ofNat,neg_div]
  congr 1
  apply mul_right_cancel₀ (show phase (-(p/k)) ≠ 0 by
    exact norm_pos_iff.mp (by rw [phase_norm]; norm_num))
  rw [phase_cancel (phase_norm _),← phase_add,add_neg_cancel,phase_zero]

#print axioms twist_cont
#print axioms signal_ae
#print axioms signal_neg
#print axioms signal_inner
#print axioms divisor_ae
#print axioms divisor_ne
#print axioms divisor_flip
#print axioms divisor_conj

end ADM.Gowdy.VolumeUV.Rigidity
