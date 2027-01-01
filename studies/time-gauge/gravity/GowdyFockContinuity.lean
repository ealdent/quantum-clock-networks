import GowdyFockSchur
import GowdyPropagator

/-! # Uniform control of the tails of the scaled transformations -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product Position UV Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

def transfer (s t : Time) (i : ℕ) : Step := scaled (freq i) s t

theorem determinant (s t : Time) (i : ℕ) : (transfer s t i).det = 1 :=
  scaled_det (freq_pos i) s.property t.property

def one (s t : Time) (i : ℕ) : Op H := plane (transfer s t) (determinant s t) i

theorem one_continuous (s : Time) (i : ℕ) (x : H) :
    Continuous (fun t : Time => one s t i x) :=
  scaled_strong (freq_pos i) s.property x

theorem one_allowed (s t : Time) : Restricted Position.h (one s t) :=
  restriction _ _ (scaled_square s.property t.property)

theorem cost (M : Step) (hm : M.det = 1) : 1 - weight M ≤ ‖M.beta‖ := by
  rcases le_total ‖M.beta‖ 1 with h|h
  · nlinarith [weight_deficit M hm,norm_nonneg M.beta]
  · linarith [weight_pos M hm]

theorem local_bound (s t : Time) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ u in 𝓝 t, ∀ i, 1 - weight (transfer s u i) ≤ d i := by
  let r := min s.val (t.val / 2)
  have hr : 0 < r := lt_min s.property (half_pos t.property)
  have hs : r ≤ s := min_le_left _ _
  have ht : r < t := (min_le_right _ _).trans_lt (half_lt_self t.property)
  refine ⟨_,(summable_excess r).div_const 2,?_⟩
  filter_upwards [(continuous_subtype_val.tendsto t).eventually (lt_mem_nhds ht)] with u hu
  intro i
  exact (cost _ (determinant s u i)).trans (beta_uniform (freq_pos i) hr hs (le_of_lt hu))

theorem local_deficit (s t : Time) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ u in 𝓝 t, ∀ i, deficit Position.h (one s u) i ≤ d i := by
  obtain ⟨d,hd,hb⟩ := local_bound s t
  refine ⟨d,hd,?_⟩
  filter_upwards [hb] with u hu
  intro i
  rw [deficit,overlap,one,overlap_eq,Complex.ofReal_re]
  exact hu i

def transport (s t : Time) : Op Sector := implement Position.h (one s t) (one_allowed s t)

theorem transport_continuous (s : Time) (x : Sector) :
    Continuous (fun t : Time => transport s t x) :=
  implement_continuous _ (one s) (one_allowed s) (one_continuous s) (local_deficit s) x

theorem transport_covariant (s t : Time) : Covariant (transfer s t) (transport s t) :=
  implement_covariant _ _ (one_allowed s t)

#print axioms one_allowed
#print axioms local_bound
#print axioms transport_continuous
#print axioms transport_covariant
end ADM.Gowdy.Fock
