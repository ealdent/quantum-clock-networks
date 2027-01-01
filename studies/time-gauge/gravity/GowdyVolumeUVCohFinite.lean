import GowdyVolumeUVCohObservable
import GowdyVolumeUVCohStability
import GowdyVolumeCompressPacket

/-! # Arbitrarily small response over any prescribed finite collection of frequencies -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


theorem read_cont (n : ℕ) (hx : X ≠ 0) : ContinuousAt (read n) X := by
  have hd : (⟪X,normalization.bounded X⟫_ℂ).re ≠ 0 := by
    rw [norm_mean,Complex.ofReal_re]
    exact (mass_pos hx).ne'
  rw [funext (read_eq n)]
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hd

theorem silent (n : ℕ) (p : Weyl.H) : read n (tensor p Ω) = 0 := by
  have he : output n (tensor p Ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [tensor_ae p Ω] with k hk
    rw [hk]
    simp [modeValue,map_smul,inner_smul_left,inner_smul_right,Ω,probe_ket,
      Product.reference,ground,ket_apply]
  rw [read,he,zero_div]

theorem finite_blind (s b : ℝ) (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ prepared s b, ‖X‖ = 1 ∧ ∀ n ∈ F, |read n X| < ε := by
  let X := tensor VolumeCompress.pulse Ω
  have hx : ‖X‖ = 1 := by rw [tensor_norm,VolumeCompress.pulse_norm,vacuum_unit,one_mul]
  have hn := norm_ne_zero_iff.mp (show ‖X‖ ≠ 0 by rw [hx]; exact one_ne_zero)
  have he : ∀ᶠ Y in 𝓝 X, ∀ n ∈ F, |read n Y| < ε := by
    refine (eventually_all_finset F).mpr fun n _ => ?_
    apply ((read_cont n hn).abs).eventually (gt_mem_nhds ?_)
    change |read n X| < ε
    rw [show read n X = 0 from silent n _,abs_zero]
    exact hε
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨Y,hy,hu,ht⟩ := near_unit s b hx hδ
  exact ⟨Y,hy,hu,hd (by rwa [dist_comm])⟩

#print axioms read_cont
#print axioms silent
#print axioms finite_blind

end ADM.Gowdy.VolumeUV.Coherence
