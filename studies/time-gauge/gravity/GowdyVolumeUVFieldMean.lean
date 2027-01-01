import GowdyVolumeUVFieldBase
import GowdyProductMeanVary
import GowdyBinary

/-! # Commuting site observables and their limiting mean -/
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

def site (b : ℝ) (n : ℕ) := Product.one ground (gate b) n
def observable (b : ℝ) (n : ℕ) := constLift (site b n)
def average (b : ℝ) (N : ℕ) (x : State) := Binary.average (observable b) N x
def residual (b : ℝ) (N : ℕ) (x : State) := average b N x - point b • x

theorem norm_point (b : ℝ) : ‖point b‖ ≤ 1 :=
  Product.vacuum_coefficient_le ground (gate b)

theorem site_comm (a b : ℝ) (i j : ℕ) (x : Radiation) :
    site a i (site b j x) = site b j (site a i x) := by
  by_cases h : i = j
  · subst j
    change ((Product.site ground i (gate b)).trans (Product.site ground i (gate a))) x =
      ((Product.site ground i (gate a)).trans (Product.site ground i (gate b))) x
    rw [← Product.site_trans,← Product.site_trans,gate,gate,push_trans,push_trans,add_comm]
  exact Product.site_commute ground h _ _ _

theorem commute (b : ℝ) (i j : ℕ) (x : State) :
    observable b i (observable b j x) = observable b j (observable b i x) :=
  constLift_commute (site_comm b b i j) x

theorem strong (b : ℝ) (x : State) :
    Tendsto (fun N => average b N x) atTop (𝓝 (point b • x)) :=
  constLift_mean (site b) (Product.mean_limit ground (gate b)) x

theorem residual_ae (b : ℝ) (N : ℕ) (x : State) :
    ⇑(residual b N x) =ᵐ[volume] fun k =>
      Product.mean ground (gate b) N (x k) - point b • x k := by
  unfold residual
  filter_upwards [Lp.coeFn_sub (average b N x) (point b • x),Lp.coeFn_smul (point b) x,
    constLift_mean_ae (site b) x N] with k h g j
  rw [h]
  exact congrArg₂ (· - ·) j g

#print axioms norm_point
#print axioms site_comm
#print axioms commute
#print axioms strong
#print axioms residual_ae

end ADM.Gowdy.VolumeUV.Field
