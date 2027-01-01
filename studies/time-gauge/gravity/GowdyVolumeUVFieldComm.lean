import GowdyVolumeUVFieldHistory
import GowdyVolumeUVFrameBase
import GowdyProductSites

/-! # Frame and momentum phase independence of all outcome probabilities -/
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

theorem gate_comm (b k a : ℝ) (n : ℕ) (x : Oscillator) :
    atSite k a n (gate b x) = gate b (atSite k a n x) := by
  simp only [atSite,centered_apply,gate,map_smul,push_add]
  rw [add_comm]

theorem chart_comm (b k a : ℝ) (n : ℕ) (x : Radiation) :
    chart k a (site b n x) = site b n (chart k a x) := by
  have ht := (site b n).continuous.continuousAt.tendsto.comp (chart_tendsto k a x)
  apply tendsto_nhds_unique (chart_tendsto k a (site b n x))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop n] with N hn
  exact (Product.finite_site ground (atSite k a) n _ _ (gate_comm b k a n)
    (Finset.range N) (Finset.mem_range.mpr hn) x).symm

theorem frame_comm (b a : ℝ) (n : ℕ) (x : State) :
    frame a (observable b n x) = observable b n (frame a x) :=
  (constLift_direct (U := site b n) (chart_regular a)
    (fun k _ z => (chart_comm b k a n z).symm) x).symm

theorem mass_comm (b : ℝ) (J : Op State)
    (h : ∀ n x, J (observable b n x) = observable b n (J x)) (x : State)
    (S : Finset (Fin N → Bool)) :
    (instrument b N).mass (J x) S = (instrument b N).mass x S := by
  apply Finset.sum_congr rfl
  intro e _
  have he := Binary.branch_intertwine (U := observable b) (V := observable b)
    J.toLinearIsometry h N e x
  change ‖Binary.branch (observable b) N e (J.toLinearIsometry x)‖^2 = ‖Binary.branch (observable b) N e x‖^2
  rw [← he,LinearIsometry.norm_map]

theorem risk_frame (b a ε : ℝ) (N : ℕ) (x : State) :
    risk b ε N (frame a x) = risk b ε N x :=
  mass_comm b (frame a) (frame_comm b a) x (bad b ε N)

theorem scalar_comm {J : Op State} {p : ℝ → ℂ}
    (h : ∀ x, ∀ᵐ k : ℝ, J x k = p k • x k) (b : ℝ) (n : ℕ) (x : State) :
    J (observable b n x) = observable b n (J x) := by
  apply Lp.ext
  unfold observable
  filter_upwards [h x,h (constLift (site b n) x),constLift_ae (site b n) x,
    constLift_ae (site b n) (J x)] with k hx ht hu hv
  rw [ht,hv,hx,hu,map_smul]

#print axioms gate_comm
#print axioms chart_comm
#print axioms frame_comm
#print axioms mass_comm
#print axioms risk_frame
#print axioms scalar_comm

end ADM.Gowdy.VolumeUV.Field
