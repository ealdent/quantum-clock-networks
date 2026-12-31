import SliceWeylTetrad

/-! # Locality and a strictly nonzero same-site response in de Sitter spacetime. -/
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
open Fock (Core radiation embed)
variable {h : ℝ}

theorem tidal_ccr (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 ≤ h) (u v : Slot)
    (r t : ℝ) (x y : X) :
    tidal p c hh u r x * tidal q c hh v t y - tidal q c hh v t y * tidal p c hh u r x =
      (((scale c h r * scale c h t : ℝ):ℂ) *
        ∑' k, kernel (p.combine q) u v (eta c t - eta c r) (x-y) k) •
          (1 : Module.End ℂ Core) :=
  Fock.radiation_comm _ _ _ _ (tidal_sum p q c hh u v r t x y)

/-- Strict cone bound in conformal time. No equality case is needed. -/
theorem spacelike (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 ≤ h) (u v : Slot)
    (hs : δ + ε + |eta c t - eta c r| / 2 < chord x y) :
    Commute (tidal p c hh u r x) (tidal q c hh v t y) := by
  apply sub_eq_zero.mp
  rw [tidal_ccr,(kernel_zero (p.combine q) u v hs).tsum_eq,mul_zero,zero_smul]

theorem scale_pos (c : ℝ) (hh : 0 < h) (t : ℝ) : 0 < scale c h t :=
  div_pos (Real.sqrt_pos.2 hh) (mul_pos zero_lt_two (pow_pos (size_pos _ _) _))

/-- At the same point all sufficiently close distinct proper times
are distinguished by the commutator, for **every** tensor component. -/
theorem timelike (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 < h) (u : Slot)
    (r : ℝ) (x : X) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ¬Commute (tidal p c hh.le u r x) (tidal q c hh.le u t x) := by
  have hη : Tendsto (fun t => eta c t - eta c r) (𝓝[≠] r) (𝓝[≠] 0) := by
    simpa only [sub_self] using ((DeSitter.eta_deriv c r).sub_const (eta c r)).tendsto_nhdsNE
      (one_div_ne_zero (size_pos c r).ne')
  filter_upwards [hη.eventually (kernel_near (p.combine q) u)] with t ht hc
  have hz := (Fock.radiation_commute_iff (tensor_sum p c hh.le u r x)
    (tensor_sum q c hh.le u t x) (tensor_zero p c hh.le u r x)
    (tensor_zero q c hh.le u t x)).mp hc
  have he := (tidal_sum p q c hh.le u u r t x x).unique hz
  rw [sub_self] at he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_pos (scale_pos c hh r) (scale_pos c hh t)).ne') ht he
#print axioms tidal_ccr
#print axioms spacelike
#print axioms scale_pos
#print axioms timelike

end Tidal

end ADM.Slice
