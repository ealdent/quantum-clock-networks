import SliceWeylCarrierBase

/-! # Uniform control of the neutral, proper-frame Weyl commutator. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}
open Quantum.HJ.Flow
open DeSitter (eta)
open Fock (Core embed six)
open Quantum.AntiWick.Infinite (neutral)
namespace Carrier

variable {K : Set (ℝ × ℝ)} {h b : ℝ}

/-- Proper-frame normalization, multiplied once for each insertion. -/
def factor (c h : ℝ) (z : ℝ × ℝ) := ((scale c h z.1 * scale c h z.2 : ℝ):ℂ)

def tetrad (R : ℕ) (p : Profile δ) (q : Profile ε) (c h : ℝ)
    (u v : Slot) (x y : X) (a : Core) (z : ℝ × ℝ) : ↥neutral :=
  factor c h z • bracket R p q c u v x y a z

theorem factor_cont (c h : ℝ) : Continuous (factor c h) := by
  have hc : Continuous (scale c h) := by
    have cs : Continuous (size c) := by unfold size; fun_prop
    exact continuous_const.div (continuous_const.mul (cs.pow 3)) fun t =>
      (mul_pos zero_lt_two (pow_pos (size_pos c t) 3)).ne'
  exact Complex.continuous_ofReal.comp ((hc.comp continuous_fst).mul (hc.comp continuous_snd))

theorem uniform_tetrad (p : Profile δ) (q : Profile ε) (c h : ℝ) (u v : Slot)
    (x y : X) (a : Core) (hK : IsCompact K) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ z ∈ K,
      ‖tetrad R p q c h u v x y a z -
       (factor c h z * response p q c u v x y z) • (six.identify R a).val‖ < b := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (factor_cont c h).continuousOn
  have hp : 0 < |M|+1 := by positivity
  filter_upwards [uniform p q c u v x y a hK (div_pos hb hp)] with R hR z hz
  rw [tetrad,← smul_smul,← smul_sub,norm_smul]
  have hm : ‖factor c h z‖ ≤ |M|+1 := by linarith [hM z hz,le_abs_self M]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    ((lt_div_iff₀' hp).mp (hR z hz))

theorem spacelike (p : Profile δ) (q : Profile ε) (c h : ℝ) (u v : Slot)
    (x y : X) (a : Core) (hK : IsCompact K)
    (hs : ∀ z ∈ K, δ + ε + |eta c z.2 - eta c z.1|/2 < chord x y) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ z ∈ K, ‖tetrad R p q c h u v x y a z‖ < b := by
  filter_upwards [uniform_tetrad p q c h u v x y a hK hb] with R hR z hz
  simpa only [response,(kernel_zero (p.combine q) u v (hs z hz)).tsum_eq,
    mul_zero,zero_smul,sub_zero] using hR z hz

#print axioms factor_cont
#print axioms uniform_tetrad
#print axioms spacelike

end Carrier
end Tidal

end ADM.Slice
