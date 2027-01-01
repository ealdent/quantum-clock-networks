import GowdyVolumeUVReverse
import GowdyVolumeUVSchur
import GowdyVolumeUVPhaseField
import GowdyVolumeUVComm

/-! # The single-pair Heisenberg laws and momentum conservation -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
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
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

/-- The predicted change of a single pair observable. All scalar
counterterms cancel from this expression. -/
def rotated (k a b : ℝ) (i : ℕ) (W : Op Oscillator) : Op Oscillator :=
  ((bare k a b i).symm.trans W).trans (bare k a b i)

theorem bare_rotated (k a b : ℝ) (i : ℕ) (W : Op Oscillator) (x : Oscillator) :
    bare k a b i (W x) = rotated k a b i W (bare k a b i x) := by
  simp only [rotated,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem tower_rotated (k a b : ℝ) (i : ℕ) (W : Op Oscillator) (x : Radiation) :
    tower k a b (site ground i W x) = site ground i (rotated k a b i W) (tower k a b x) := by
  have he := VolumeUVProduct.implement_implements ground _ (admissible k a b)
  refine he i W _ ?_ x
  intro y
  rw [dressed,phased_apply,phased_apply,map_smul,bare_rotated]

theorem tower_return (k a b : ℝ) (i : ℕ) (W : Op Oscillator) (x : Radiation) :
    tower k b a (site ground i (rotated k a b i W) x) =
      site ground i W (tower k b a x) := by
  apply (tower k a b).injective
  rw [tower_comp,tower_self,tower_rotated,tower_comp,tower_self]

/-- Locality in this definition is in signed momentum only. No position
inequality, clock law or fibre decomposition is required. -/
structure Implements (U : ℝ → ℝ → Op State) : Prop where
  momentum : Locality U
  compose : ∀ a b c x, U b c (U a b x) = U a c x
  pair : ∀ a b i (W : Op Oscillator) (x : State), ∀ᵐ k : ℝ,
    U a b (lift (site ground i W) x) k = site ground i (rotated k a b i W) (U a b x k)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ}

theorem phase_cancel {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

theorem Realizes.implements (h : Realizes U L) : Implements U where
  momentum := h.locality
  compose a b c x := by
    apply Lp.ext
    filter_upwards [h.action b c (U a b x), h.action a b x, h.action a c x, h.unit b]
      with k hc hb ha hu
    rw [hc,hb,ha,map_smul,tower_comp,smul_smul,← mul_assoc,mul_assoc (L c k),
      phase_cancel hu,mul_one]
  pair a b i W x := by
    filter_upwards [h.action a b (lift (site ground i W) x),h.action a b x,
      ArealFree.lift_ae (site ground i W) x] with k hx hy hw
    rw [hx,hy,hw,tower_rotated,map_smul]

#print axioms rotated
#print axioms bare_rotated
#print axioms tower_rotated
#print axioms tower_return
#print axioms Implements
#print axioms phase_cancel
#print axioms Realizes.implements

end ADM.Gowdy.VolumeUV
