import GowdyVolumeUVFieldVary

/-! # An explicit finite binary readout and its statistical error -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

def instrument (b : ℝ) (N : ℕ) := Binary.joint (observable b) N
def budget (b : ℝ) (N : ℕ) (x : State) := ‖residual b N x‖^2 + ‖x‖^2 / (N:ℝ)

theorem variance (b : ℝ) (hN : 0 < N) (x : State) :
    ∑ e, (Binary.read e - (point b).re)^2 * (instrument b N).born x e ≤
      budget b N x :=
  Binary.variance_complex (commute b) hN x (point b)

theorem bad_mass (b : ℝ) (hN : 0 < N) (x : State) (S : Finset (Fin N → Bool))
    {δ : ℝ} (hd : 0 < δ) (he : ∀ e ∈ S, δ ≤ |Binary.read e - (point b).re|) :
    (instrument b N).mass x S ≤ budget b N x / δ^2 := by
  rw [le_div_iff₀' (sq_pos_of_pos hd),Single.Instrument.mass,Finset.mul_sum]
  refine le_trans ?_ (variance b hN x)
  calc
    _ ≤ ∑ e ∈ S, (Binary.read e - (point b).re)^2 * (instrument b N).born x e := by
      refine Finset.sum_le_sum (fun e hs => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      simpa only [sq_abs] using pow_le_pow_left₀ hd.le (he e hs) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem budget_limit (B : ℕ → ℝ) {X : ℕ → State} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun N => budget (B N) N (X N)) atTop (𝓝 0) := by
  have hl := ((varying_input B hX).norm.pow 2).add
    ((hX.norm.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [budget] using hl

def Tail (M : ℕ) (x : State) : Prop := ∀ᵐ k : ℝ, Product.TailVacuum ground M (x k)

theorem Tail.budget_bound {M : ℕ} (h : Tail M x) (b : ℝ) (hM : M ≤ N) (hN : 0 < N) :
    budget b N x ≤ (2 / (N:ℝ) + 4 * ((M:ℝ)/N)^2) * ‖x‖^2 := by
  let c := ((N:ℝ) + 4*(M:ℝ)^2) / (N:ℝ)^2
  have hb : ‖residual b N x‖^2 ≤ c * ‖x‖^2 := by
    rw [← ArealEnergy.integral_norm_sq,← ArealEnergy.integral_norm_sq x,← integral_const_mul]
    refine integral_mono_ae (ArealEnergy.integrable_norm_sq _)
      ((ArealEnergy.integrable_norm_sq _).const_mul c) ?_
    filter_upwards [h,residual_ae b N x] with k hk he
    rw [he]
    exact hk.mean_sq_le (gate b) hM hN.ne'
  refine (add_le_add hb (le_refl (‖x‖^2 / (N:ℝ)))).trans ?_
  unfold c
  exact le_of_eq (by field_simp; ring)

#print axioms variance
#print axioms bad_mass
#print axioms budget_limit
#print axioms Tail.budget_bound

end ADM.Gowdy.VolumeUV.Field
