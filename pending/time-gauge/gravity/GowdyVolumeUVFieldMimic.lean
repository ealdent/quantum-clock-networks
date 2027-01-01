import GowdyVolumeUVFieldSqueeze
import GowdyVolumeUVFieldPropagation

/-! # At any finite resolution another preparation exactly reproduces every outcome -/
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

def mimic (a b : ℝ) (N : ℕ) : Op State :=
  constLift (cutoff ground (fun _ => squeeze ((b-a)/2)) N)

theorem mimic_site (a b : ℝ) (hn : n < N) (x : State) :
    mimic a b N (observable a n x) = observable b n (mimic a b N x) := by
  let S := cutoff ground (fun _ => squeeze ((b-a)/2)) N
  have he (v : Radiation) : S (site a n v) = site b n (S v) :=
    Product.finite_site ground _ _ _ _ (squeeze_gate a b) (Finset.range N)
      (Finset.mem_range.mpr hn) v
  apply Lp.ext
  change ⇑(constLift S (constLift (site a n) x)) =ᵐ[volume] ⇑(constLift (site b n) (constLift S x))
  filter_upwards [constLift_ae S (constLift (site a n) x),constLift_ae (site a n) x,
    constLift_ae (site b n) (constLift S x),constLift_ae S x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,he]

theorem mimic_branch (a b : ℝ) (hn : n ≤ N) (e : Fin n → Bool) (x : State) :
    mimic a b N (Binary.branch (observable a) n e x) =
      Binary.branch (observable b) n e (mimic a b N x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hp (d : Bool) : mimic a b N (Binary.port (observable a n) d x) =
        Binary.port (observable b n) d (mimic a b N x) := by
      simp only [Binary.port_apply,← Complex.coe_smul,map_smul,map_add,mimic_site a b hn]
    rw [Binary.branch,Binary.branch,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ih (by omega),hp]

theorem mimic_law (a b : ℝ) (hn : n ≤ N) (x : State) (S : Finset (Fin n → Bool)) :
    (instrument b n).mass (mimic a b N x) S = (instrument a n).mass x S := by
  apply Finset.sum_congr rfl
  intro e _
  change ‖Binary.branch (observable b) n e (mimic a b N x)‖^2 =
    ‖Binary.branch (observable a) n e x‖^2
  rw [← mimic_branch a b hn,(mimic a b N).norm_map]

#print axioms mimic_site
#print axioms mimic_branch
#print axioms mimic_law

end ADM.Gowdy.VolumeUV.Field
