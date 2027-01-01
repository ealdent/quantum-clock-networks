import TorusCanonicalTestingChi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Necessary sample size for two alternatives -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι] {q : ι → ℝ} {m e : ℝ} {d : Record ι n → ℝ}

/-- A finite-record test of any kind must separate the two product laws.
This form also excludes perfect discrimination when the reference has full support. -/
theorem testing_power (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hpos : ∀ i, 0 < q i) (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1)
    (hf : e < 1/2) (hP : 1 - e ≤ ∑ a, weight p a * d a)
    (hQ : ∑ a, weight q a * d a ≤ e) :
    (1-2*e)^2 ≤ ((ratioMoment p q)^n - 1)*(e*(1-e)) := by
  rw [← ratioMoment_weight]
  exact testing_moment (weight_sum h1 n) (weight_sum hq n)
    (fun a => Finset.prod_pos fun j _ => hpos (a j)) hd hf hP hQ

/-- The conditional probability of voting for the first alternative may
depend arbitrarily on the full ordered record. Only the second alternative
needs a uniform lower bound on its one-trial probabilities. -/
theorem testing (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1) (he : 0 < e) (hf : e < 1/2)
    (hP : 1 - e ≤ ∑ a, weight p a * d a) (hQ : ∑ a, weight q a * d a ≤ e) :
    m * Real.log (1 + (1-2*e)^2/(e*(1-e))) ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  have hpos (i) := hm.trans_le (hmin i)
  have hmom : 0 ≤ ratioMoment p q := Finset.sum_nonneg fun i _ =>
    div_nonneg (pow_nonneg (hp i) _) (hpos i).le
  have he' : 0 < e*(1-e) := mul_pos he (by linarith only [hf])
  have hstat : 1 + (1-2*e)^2/(e*(1-e)) ≤ (ratioMoment p q)^n := by
    have hh := (div_le_iff₀ he').mpr (testing_power h1 hq hpos hd hf hP hQ)
    linarith only [hh]
  have hexp : (ratioMoment p q)^n ≤ Real.exp ((n:ℝ) * ((Fintype.card ι:ℝ)*ε^2/m)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ hmom ((ratioMoment_le h1 hq hm hmin hclose).trans ?_) _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have ht := (Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (sq_nonneg _) he'.le))).mpr (hstat.trans hexp)
  calc
    _ ≤ m * ((n:ℝ)*((Fintype.card ι:ℝ)*ε^2/m)) := mul_le_mul_of_nonneg_left ht hm.le
    _ = _ := by field_simp

theorem testing_quarter (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1)
    (hP : 3/4 ≤ ∑ a, weight p a * d a) (hQ : ∑ a, weight q a * d a ≤ 1/4) :
    m/2 ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  have hl := testing hp h1 hq hm hmin hclose hd (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by norm_num; exact hP) hQ
  refine le_trans ?_ hl
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 7/3)
  norm_num at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh hm.le,hm]

/-- Deterministic event version. Membership votes for the first law. -/
theorem testing_event (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hm : 0 < m) (hmin : ∀ i, m ≤ q i) (hclose : ∀ i, |p i - q i| ≤ ε)
    {S : Finset (Record ι n)} (he : 0 < e) (hf : e < 1/2)
    (hP : 1 - e ≤ mass p S) (hQ : mass q S ≤ e) :
    m * Real.log (1 + (1-2*e)^2/(e*(1-e))) ≤ (Fintype.card ι:ℝ) * n * ε^2 := by
  refine testing (d:=fun a => if a ∈ S then 1 else 0) hp h1 hq hm hmin hclose
    (fun a => by by_cases ha : a ∈ S <;> simp [ha]) he hf ?_ ?_
  · simpa [mass,← Finset.sum_filter] using hP
  · simpa [mass,← Finset.sum_filter] using hQ

#print axioms testing_power
#print axioms testing
#print axioms testing_quarter
#print axioms testing_event
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials
