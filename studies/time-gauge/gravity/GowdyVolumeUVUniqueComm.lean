import GowdyVolumeUVUniqueBase

/-! # The relative unitary acts as a single phase on every momentum fibre -/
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

def probe (s : ℕ × Op Oscillator) : Op Radiation := site ground s.1 s.2

theorem probes_total (A : Radiation →L[ℂ] Radiation)
    (hc : ∀ s x, A (probe s x) = probe s (A x)) : ∃ z : ℂ, ∀ x, A x = z • x :=
  VolumeUVSchur.scalar ground A (fun i W => hc (i,W))

theorem diagonal_commutant {R : Op State} (hr : ∀ x : State, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    (hc : ∀ s x, R (lift (probe s) x) = lift (probe s) (R x)) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧ ∀ x : State, ∀ᵐ k : ℝ, R x k = L k • x k := by
  have ht (f : Weyl.H) : ∃ g : Weyl.H, R (tensor f Ω) = tensor g Ω := by
    obtain ⟨g,hg⟩ := VolumeUVComm.tensor_exists (W := probe) probes_total hc vacuum_unit f
    exact ⟨g,hg Ω⟩
  obtain ⟨L,hL,he⟩ := VolumeUVPhaseField.phase_field vacuum_unit hr ht
  exact ⟨L,hL,VolumeUVComm.extend (W := probe) probes_total hc vacuum_unit he⟩

variable {U : ℝ → ℝ → Op State}

/-- Compose the candidate with the inverse reference evolution. -/
def difference (U : ℝ → ℝ → Op State) (t : ℝ) : Op State :=
  (U 0 t).trans (flow (fun _ => 0) t 0)

theorem difference_ae (U : ℝ → ℝ → Op State) (t : ℝ) (x : State) :
    ∀ᵐ k : ℝ, difference U t x k = tower k t 0 (U 0 t x k) := by
  filter_upwards [flow_ae (fun _ => 0) t 0 (U 0 t x)] with k he
  rw [difference,LinearIsometryEquiv.trans_apply,he,sub_zero,mul_zero,phase_zero,one_smul]

theorem Implements.commutes (h : Implements U) (t : ℝ) (s : ℕ × Op Oscillator) (x : State) :
    difference U t (lift (probe s) x) = lift (probe s) (difference U t x) := by
  apply Lp.ext
  filter_upwards [difference_ae U t (lift (probe s) x),difference_ae U t x,
    h.pair 0 t s.1 s.2 x,ArealFree.lift_ae (probe s) (difference U t x)] with k ha hb hc hd
  rw [ha,hd,hb,probe,hc,tower_return]

theorem Implements.relative (h : Implements U) (t : ℝ) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧
      ∀ x : State, ∀ᵐ k : ℝ, difference U t x k = L k • x k := by
  refine diagonal_commutant ?_ (h.commutes t)
  intro x
  filter_upwards [h.momentum 0 t x,difference_ae U t x] with k hc he hz
  rw [he,hc hz,map_zero]

#print axioms probes_total
#print axioms diagonal_commutant
#print axioms difference_ae
#print axioms Implements.commutes
#print axioms Implements.relative

end ADM.Gowdy.VolumeUV
