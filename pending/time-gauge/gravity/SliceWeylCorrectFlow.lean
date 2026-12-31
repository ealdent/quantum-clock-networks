import SliceWeylCorrectEnergy
import SliceWeylEscape
import SliceHardyCostFlow

/-! # A uniform dynamical estimate on a fixed occupation window. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

def supported (A : Finset Occ) (v : Space) : Prop :=
  ∀ μ, incl v μ ≠ 0 → μ ∈ A

/-- The estimate is uniform in the number of occupied basis labels. -/
theorem dynamics_le {E : Lift.Scheme} (g : Lift.Reserve E) {R : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    {v : Space} (h : ∀ μ, incl v μ ≠ 0 → |t| * |Lift.relative E R μ - total μ| ≤ b) :
    ‖flow t (g.seat R v) - Escape.tone (E.fee R) t • g.seat R (flow t v)‖ ≤ b * ‖v‖ := by
  let a := E.fee R * t
  have hp : phase a * Escape.tone (E.fee R) t = 1 := by
    change phase a * phase (-a) = 1
    rw [← phase_add,add_neg_cancel]
    simp [WaveSharp.phase]
  have hn (u : Space) : ‖phase a • u‖ = ‖u‖ := by rw [norm_smul,phase_norm,one_mul]
  rw [← hn,smul_sub,smul_smul,hp,one_smul,← g.intertwine,← map_sub,LinearIsometry.norm_map]
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun μ => ?_) (Escape.mass_sum _) ((Escape.mass_sum v).mul_left (b^2))
  simp only [Escape.energyMass,map_sub,lp.coeFn_sub,Pi.sub_apply,Lift.dynamics_entry,
    flow_apply,evolution_coeff,← sub_mul,norm_mul,mul_pow]
  by_cases hv : incl v μ = 0
  · rw [hv]; simp
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _)
  change ‖phase (-(Lift.relative E R μ * t)) - phase (-(total μ * t))‖ ≤ b
  apply le_trans ((Hardy.phase_distance _ _).trans (min_le_right _ _))
  rw [show -(Lift.relative E R μ * t) - -(total μ * t) =
    -(t * (Lift.relative E R μ - total μ)) by ring, abs_neg,abs_mul]
  exact h μ hv

def alphabet (A : Finset Occ) : Finset Momentum := A.image charge

theorem alphabet_mem {A : Finset Occ} {μ : Occ} (h : μ ∈ A) :
    charge μ ∈ alphabet A := Finset.mem_image_of_mem _ h

theorem eventually_entry (m : ℕ) (A : Finset Occ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ μ ∈ A,
      (R:ℝ)^m * |Lift.relative (adjusted m (alphabet A)) R μ - total μ| < b := by
  apply (eventually_all_finset A).mpr
  intro μ hμ
  have hn := (order_limit m (alphabet_mem hμ)).abs
  rw [abs_zero] at hn
  filter_upwards [hn.eventually (gt_mem_nhds hb)] with R hR
  rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)^m)] at hR

#print axioms dynamics_le
#print axioms alphabet_mem
#print axioms eventually_entry

end Tidal.Fock.Reserve

end ADM.Slice
