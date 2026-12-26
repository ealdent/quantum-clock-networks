import Formal.ClockOverlapReduction

/-! Separation of sectors in both the energy and the norm. The
complement of the single occupied bond costs at least two units. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident ComplexConjugate
open Resident.Ring (Mask Legal)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] (h : 2 ≤ n) (q : Mask n) (μ : ℝ)

theorem level_split (f : State n) :
    level h q μ f = energy shift (test q) μ (restrict f) + level h q μ (extras f) := by
  let t (g : State n) (x : Raw n) := conj (g x) * device h q μ g x
  have p (x : Raw n) (k : penalty x ≠ 0) : t f x - t (extras f) x = 0 := by
    simp only [t,away h q μ f x k,show extras f x = f x from if_neg k,sub_self]
  have w := sum_valid _ p
  rw [sum_sub_distrib] at w
  have v (z : Position n) : extras f (embed z) = 0 := if_pos (embed_zero z)
  simp only [t,restriction,v,map_zero,zero_mul,sub_zero] at w
  rw [level,level,energy,Law.inner,Law.inner,Law.inner,← sub_eq_iff_eq_add]
  exact congrArg Complex.re w

theorem mass_split (f : State n) :
    Law.mass f = Law.mass (restrict f) + Law.mass (extras f) := by
  have k (x : Raw n) (t : penalty x ≠ 0) :
      Complex.normSq (f x) - Complex.normSq (extras f x) = 0 := by simp [extras,t]
  rw [← sub_eq_iff_eq_add,Law.mass,Law.mass,Law.mass,← sum_sub_distrib,sum_valid _ k]
  simp [extras,embed_zero,restrict]

omit [NeZero n] in
theorem expensive (hp : 0 ≤ μ) (f : State n) :
    2 * Law.mass (extras f) ≤ level h q μ (extras f) := by
  rw [form]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hp
    (sum_nonneg fun _ _ => Law.positive_mass _)))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Law.energy_eq]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => Law.positive_mass _))
  refine sum_le_sum fun x _ => ?_
  change Complex.normSq (extras f x) ≤ (penalty x:ℝ) * _
  by_cases e : penalty x = 0
  · simp [extras,e]
  · exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)

def extend (u : Wave (Legal n)) (x : Raw n) := if k : penalty x = 0 then
  u (((clean x).mp k).choose) else 0

theorem recovered (u : Wave (Legal n)) : restrict (extend u) = u := by
  funext z
  rw [restrict,Function.comp_apply,extend,dif_pos (embed_zero z)]
  exact congrArg u (distinct (Exists.choose_spec ((clean _).mp (embed_zero z))).symm)

theorem supported (u : Wave (Legal n)) : extras (extend u) = 0 := by
  funext x
  by_cases k : penalty x = 0 <;> simp [extras,extend,k]

theorem realization (u : Wave (Legal n)) :
    level h q μ (extend u) = energy shift (test q) μ u ∧
    Law.mass (extend u) = Law.mass u := by
  rw [level_split,mass_split (extend u),recovered,supported]
  simp [level,Law.inner,Law.mass]

end ClockNetwork.Overlap.Book
