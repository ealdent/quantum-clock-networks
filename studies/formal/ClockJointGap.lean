import Formal.ClockProfiles
import Formal.ClockGapLimit

/-!
The same leading gap in a single stationary system with internal
program registers. Arbitrary independent local preparations, varying
with system size, are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Program Real

omit [NeZero n] [Fact (2 < n)] in
section

variable {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}

def jointQuotients (F : Board G B) (h : Program.Field V) : Set ℝ :=
  {q | ∃ u, orth h u F ∧ 0 < Program.norm u ∧ Program.energy F h u / Program.norm u = q}

def jointGap (F : Board G B) (h : Program.Field V) : ℝ := sInf (jointQuotients F h)

theorem joint_bounded (F : Board G B) (h : Program.Field V) : BddBelow (jointQuotients F h) := by
  refine ⟨0,?_⟩
  rintro a ⟨u,_,p,rfl⟩
  exact div_nonneg (Program.nonneg ..) p.le

theorem cycle_factor (n : ℕ) (h : 6 ≤ n) : 1 ≤ (baseRate n)⁻¹ := by
  have a := Real.pi_pos
  have g : 6 ≤ (n:ℝ) := by exact_mod_cast h
  have t : 0 < π / n := div_pos a (by linarith)
  have r : π / n ≤ π / 6 := div_le_div_of_nonneg_left a.le (by norm_num) g
  have p := sin_pos_of_pos_of_lt_pi t (by linarith)
  have q := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) r
  rw [sin_pi_div_six] at q
  rw [one_le_inv_iff₀,baseRate]
  exact ⟨by positivity,by nlinarith⟩

end

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))

theorem joint_trial : upper n ∈ jointQuotients F h := by
  have p : (n:ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have m := multiplicity_pos n
  have c : orth h (profile F h ZMod.stdAddChar) F := by
    apply profile_orth
    intro q
    simp only [centered,lift_on,sum_site _ ZMod.stdAddChar,first_sum,smul_zero]
  have w : Program.norm (profile F h ZMod.stdAddChar) = multiplicity n * (n:ℝ) := by
    apply profile_norm
    intro q
    rw [lift_weight,sum_site_real _ (fun i => Complex.normSq (ZMod.stdAddChar i))]
    simp [harmonic_unit,ZMod.card]
  refine ⟨_,c,by rw [w]; exact mul_pos m p,?_⟩
  rw [profile_energy _ _ _ (track n),cycle_energy,first_weight,w,upper]
  field_simp

theorem joint_bounds (hn : 6 ≤ n) : lower n ≤ jointGap F h ∧ jointGap F h ≤ upper n := by
  refine ⟨le_csInf ⟨_,joint_trial F h⟩ ?_,csInf_le (joint_bounded ..) (joint_trial F h)⟩
  rintro q ⟨u,o,p,rfl⟩
  have k : 0 < resistance n := zero_lt_one.trans_le resistance_ge
  rw [lower_eq,le_div_iff₀ p,inv_mul_le_iff₀ k]
  exact combined h u F o (cycle_factor n hn) le_rfl

open Filter Topology

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem joint_limit {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    (growth : Tendsto N atTop atTop)
    {C : ℕ → Type} [∀ k, Fintype (C k)]
    (U : ∀ k, Board (graph (N k)) (C k)) (a : ∀ k, Program.Field (ZMod (N k))) :
    Tendsto (fun k => (N k:ℝ)^4 * jointGap (U k) (a k)) atTop (𝓝 (8*π^2)) := by
  have past := growth.eventually (eventually_ge_atTop 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_limit.comp growth)
    (upper_limit.comp growth) ?_ ?_
  · filter_upwards [past] with k hk
    exact mul_le_mul_of_nonneg_left (joint_bounds (U k) (a k) hk).1 (by positivity)
  filter_upwards [past] with k hk
  exact mul_le_mul_of_nonneg_left (joint_bounds (U k) (a k) hk).2 (by positivity)

end ClockNetwork.Circle
