import Formal.RingPure

/-!
Quantitative calibration on a ring with one edge omitted. A word is
the subset of sensing edges whose initial qubit is 1. Both constants
are assigned the same response of the normalized central sector.
-/
noncomputable section
namespace RingForest
open RingRows RingTensor RingPure RingLimit
open scoped ComplexConjugate

variable {E : Type*} [Fintype E] [DecidableEq E]

structure Report (E : Type*) where
  value : E → ℂ
  unit : ∀ i, ‖value i‖ = 1

def central (b : Finset E → ℂ) := (b ∅ + b Finset.univ) / rootTwo
def response (b : Finset E → ℂ) (s : Finset E) :=
  if s = ∅ ∨ s = Finset.univ then central b else b s

def targets (i : E) := Finset.univ.filter (fun s : Finset E => i ∈ s)

def factor (s : Finset E) : ℝ :=
  if s = ∅ ∨ s = Finset.univ then Real.sqrt 2 else 1

def rate (i : E) (s : Finset E) := factor s * factor (s.erase i)

theorem factor_le (s : Finset E) : 1 ≤ factor s := by
  unfold factor
  split
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  · exact le_rfl

theorem rate_le (i : E) (s : Finset E) : 1 ≤ rate i s :=
  one_le_mul_of_one_le_of_one_le (factor_le _) (factor_le _)

def error (b : Finset E → ℂ) (U : Report E) (i : E) (s : Finset E) :=
  ‖response b s - U.value i * response b (s.erase i)‖

def energy (b : Finset E → ℂ) (U : Report E) : ℝ :=
  ∑ i, ∑ s ∈ targets i, rate i s * (error b U i s)^2

theorem energy_nonneg (b : Finset E → ℂ) (U : Report E) : 0 ≤ energy b U :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (zero_le_one.trans (rate_le i s)) (sq_nonneg _)

theorem single_error (b : Finset E → ℂ) (U : Report E) (s : Finset E) {i : E}
    (hi : i ∈ s) : error b U i s ≤ Real.sqrt (energy b U) := by
  have nonneg (j : E) (t : Finset E) : 0 ≤ rate j t * (error b U j t)^2 :=
    mul_nonneg (zero_le_one.trans (rate_le j t)) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ rate i s * (error b U i s)^2 := le_mul_of_one_le_left (sq_nonneg _) (rate_le _ _)
    _ ≤ ∑ t ∈ targets i, rate i t * (error b U i t)^2 :=
      Finset.single_le_sum (fun t _ => nonneg i t) (by simp [targets,hi])
    _ ≤ _ := Finset.single_le_sum
      (f := fun j => ∑ t ∈ targets j, rate j t * (error b U j t)^2)
      (fun j _ => Finset.sum_nonneg fun t _ => nonneg j t) (Finset.mem_univ _)

/-- Fill the omitted edge d by the unique phase that makes the product one.
No consistency around the ring is assumed of the reported estimates. -/
def correction (U : Report E) (d i : E) :=
  if i = d then ∏ j ∈ Finset.univ.erase d, U.value j else conj (U.value i)

def gauge (U : Report E) (d : E) (s : Finset E) := ∏ i ∈ s, correction U d i

theorem correction_norm (U : Report E) (d i : E) : ‖correction U d i‖ = 1 := by
  unfold correction
  split
  · rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => U.unit j
  · rw [Complex.norm_conj,U.unit]

theorem gauge_norm (U : Report E) (d : E) (s : Finset E) : ‖gauge U d s‖ = 1 := by
  rw [gauge,norm_prod]
  exact Finset.prod_eq_one fun i _ => correction_norm U d i

theorem gauge_full (U : Report E) (d : E) : gauge U d Finset.univ = 1 := by
  let z := ∏ i ∈ Finset.univ.erase d, U.value i
  have n : ‖z‖ = 1 := by
    unfold z
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => U.unit j
  have e : (∏ i ∈ Finset.univ.erase d, correction U d i) = conj z := by
    unfold z
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.mem_erase.mp hi).1
  rw [gauge,← Finset.prod_erase_mul _ _ (Finset.mem_univ d),e]
  have hd : correction U d d = z := if_pos rfl
  rw [hd,Complex.conj_mul',n]
  norm_num

def adjusted (b : Finset E → ℂ) (U : Report E) (d : E) (s : Finset E) :=
  gauge U d s * response b s

theorem adjusted_step (b : Finset E → ℂ) (U : Report E) (d : E) (s : Finset E)
    {i : E} (hi : i ∈ s) (ne : i ≠ d) :
    ‖adjusted b U d s - adjusted b U d (s.erase i)‖ ≤ Real.sqrt (energy b U) := by
  have inv : gauge U d s * U.value i = gauge U d (s.erase i) := by
    rw [gauge,← Finset.prod_erase_mul _ _ hi,correction,if_neg ne,mul_assoc,
      Complex.conj_mul',U.unit,Complex.ofReal_one,one_pow,mul_one]
    rfl
  have eq : adjusted b U d s - adjusted b U d (s.erase i) =
      gauge U d s * (response b s - U.value i * response b (s.erase i)) := by
    unfold adjusted
    rw [mul_sub,← mul_assoc,inv]
  rw [eq,norm_mul,gauge_norm,one_mul]
  exact single_error _ _ _ hi

omit [Fintype E] in
theorem path (g : Finset E → ℂ) (d : E) {r : ℝ}
    (step : ∀ s : Finset E, ∀ i ∈ s, i ≠ d → ‖g s - g (s.erase i)‖ ≤ r)
    (s : Finset E) (avoid : d ∉ s) : ‖g s - g ∅‖ ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.mem_insert,not_or] at avoid
    have ne := Ne.symm avoid.1
    have a := step (insert i s) i (Finset.mem_insert_self _ _) ne
    rw [Finset.erase_insert hi] at a
    have b := ih avoid.2
    have c := norm_sub_le (g (insert i s) - g s) (g ∅ - g s)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (g ∅)] at c
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [a,b,c]

/-- Follow a path from the empty or full word, whichever agrees at d. -/
theorem calibrated_distance (b : Finset E → ℂ) (U : Report E) (d : E) (s : Finset E) :
    ‖adjusted b U d s - central b‖^2 ≤ (Fintype.card E : ℝ)^2 * energy b U := by
  let r := Real.sqrt (energy b U)
  have rr : 0 ≤ r := Real.sqrt_nonneg _
  have cap (t : Finset E) : (t.card : ℝ)*r ≤ (Fintype.card E : ℝ)*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast t.card_le_univ) rr
  have large : ‖adjusted b U d s - central b‖ ≤ (Fintype.card E : ℝ)*r := by
    by_cases hi : d ∈ s
    · have step (a : Finset E) (i : E) (h : i ∈ a) (ne : i ≠ d) :
          ‖adjusted b U d aᶜ - adjusted b U d (a.erase i)ᶜ‖ ≤ r := by
        rw [Finset.compl_erase, norm_sub_rev]
        have t := adjusted_step b U d (insert i aᶜ) (Finset.mem_insert_self _ _) ne
        rwa [Finset.erase_insert (by simp [h])] at t
      have h := (path (fun a => adjusted b U d aᶜ) d step sᶜ (by simp [hi])).trans (cap sᶜ)
      simpa only [compl_compl, Finset.compl_empty, adjusted, gauge_full, one_mul, response,
        or_true, if_true] using h
    · have h := (path (adjusted b U d) d (fun t i => adjusted_step b U d t (i := i))
        s hi).trans (cap s)
      simpa [adjusted,gauge,response] using h
  have h := pow_le_pow_left₀ (norm_nonneg _) large 2
  rw [mul_pow,show r^2 = energy b U from Real.sq_sqrt (energy_nonneg _ _)] at h
  exact h
