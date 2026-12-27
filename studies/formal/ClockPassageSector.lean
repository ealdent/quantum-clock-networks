import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A logical input maximally entangled with its reference is encoded by matching
the clock to the probe. A clock-local reader leaves the probe and reference
indices equal. Its post-read amplitudes B (j,k) i include the input factor
1/√d. Here k is the final clock label, i the common probe and reference label,
and j includes the outcome, discarded environment and any refinement.
All branches count. The two probabilities refer to separate tests on copies.
-/
noncomputable section
namespace ClockNetwork.PassageSector
open scoped ComplexConjugate
open Finset Real

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable (B : J × I → I → ℂ) (phase : J → I → ℂ)

/-- Membership in the original zero-energy sector, ignoring all reports. -/
def retention : ℝ := ∑ x, ‖B x x.2‖ ^ 2

/-- An all-trials test of the reported conditional phase operation. -/
def score : ℝ :=
  (∑ x : J × I, ‖∑ i, conj (phase x.1 i) * B x i‖ ^ 2) / (Fintype.card I : ℝ)

/-- Weight outside the original sector. -/
def outside : ℝ := ∑ x, ∑ i ∈ univ.erase x.2, ‖B x i‖ ^ 2

def Normalized : Prop := (∑ x, ∑ i, ‖B x i‖ ^ 2) = 1

theorem split (h : Normalized B) : outside B + retention B = 1 := by
  rw [outside, retention, ← sum_add_distrib]
  exact (sum_congr rfl (fun x _ => sum_erase_add _ _ (mem_univ x.2))).trans h

theorem retained_iff (h : Normalized B) : retention B = 1 ↔
    ∀ x i, i ≠ x.2 → B x i = 0 := by
  have z := split B h
  constructor
  · intro e
    have off : outside B = 0 := by linarith
    have u := (sum_eq_zero_iff_of_nonneg
      (fun x _ => sum_nonneg fun i _ => sq_nonneg ‖B x i‖)).mp off
    intro x i hi
    have v := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖B x i‖)).mp (u x (mem_univ x)) i (mem_erase.mpr ⟨hi,mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp v)
  · intro e
    have off : outside B = 0 := sum_eq_zero fun x _ =>
      sum_eq_zero fun i m => by rw [e x i (mem_erase.mp m).1]; simp
    linarith

/-- Even for one branch, the unread final clock removes every off-diagonal
entry of the conditional probe-reference state if the sector is preserved. -/
theorem classical_report (h : Normalized B) (e : retention B = 1)
    (j : J) {i l : I} (different : i ≠ l) :
    ∑ k, B (j,k) i * conj (B (j,k) l) = 0 := by
  have z := (retained_iff B h).mp e
  apply sum_eq_zero
  intro k _
  by_cases eq : i = k
  · subst k
    simp [z (j,i) l different.symm]
  · simp [z (j,k) i eq]

theorem stationary (h : Normalized B) (e : retention B = 1)
    (unit : ∀ j i, ‖phase j i‖ = 1) : score B phase = 1 / (Fintype.card I : ℝ) := by
  unfold score
  congr 1
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem x.2 (mem_univ _) (fun i _ hi => by
    rw [(retained_iff B h).mp e x i hi, mul_zero]), norm_mul, Complex.norm_conj,
    unit, one_mul]

/-- The off-diagonal part of the amplitude in each reported branch. -/
def tail (x : J × I) := ∑ i ∈ univ.erase x.2, conj (phase x.1 i) * B x i

omit [Fintype J] in
theorem tail_bound (unit : ∀ j i, ‖phase j i‖ = 1) (x : J × I) :
    ‖tail B phase x‖ ^ 2 ≤ ((Fintype.card I : ℝ) - 1) *
      ∑ i ∈ univ.erase x.2, ‖B x i‖ ^ 2 := by
  have first := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (univ.erase x.2)
    (fun i => conj (phase x.1 i) * B x i)) 2
  simp only [norm_mul, Complex.norm_conj, unit, one_mul] at first
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase x.2) (fun _ => (1 : ℝ)) (fun i => ‖B x i‖)
  have pos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨x.2⟩
  refine first.trans ?_
  simpa [card_erase_of_mem, Nat.cast_sub pos] using h

theorem two_pieces {X : Type*} [Fintype X] (f g : X → ℂ) :
    ∑ x, ‖f x + g x‖ ^ 2 ≤
      (√(∑ x, ‖f x‖ ^ 2) + √(∑ x, ‖g x‖ ^ 2)) ^ 2 := by
  have a : 0 ≤ ∑ x, ‖f x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ ∑ x, ‖g x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have cross := Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ
    (fun x => ‖f x‖) (fun x => ‖g x‖))
  rw [Real.sqrt_mul a] at cross
  calc
    _ ≤ ∑ x, (‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_sq,
        Real.sq_sqrt a, Real.sq_sqrt b]
      linarith

/-- Sharp upper bound for any reader, any basis of probe phases,
and any finite discarded system included in the branch index. -/
theorem frontier [Nonempty I] (h : Normalized B) (unit : ∀ j i, ‖phase j i‖ = 1) :
    Fintype.card I * score B phase ≤
      (√(retention B) + √(((Fintype.card I : ℝ) - 1) * (1 - retention B))) ^ 2 := by
  let f := fun x : J × I => conj (phase x.1 x.2) * B x x.2
  have main : (∑ x, ‖f x‖ ^ 2) = retention B := by
    simp only [f, norm_mul, Complex.norm_conj, unit, one_mul, retention]
  have rest : (∑ x, ‖tail B phase x‖ ^ 2) ≤
      ((Fintype.card I : ℝ) - 1) * (1 - retention B) := by
    rw [← eq_sub_of_add_eq (split B h), outside, mul_sum]
    exact sum_le_sum fun x _ => tail_bound B phase unit x
  have expand (x : J × I) :
      (∑ i, conj (phase x.1 i) * B x i) = f x + tail B phase x := by
    exact (add_sum_erase _ _ (mem_univ x.2)).symm
  rw [score, mul_div_cancel₀ _ (by positivity : (Fintype.card I : ℝ) ≠ 0)]
  simp_rw [expand]
  apply (two_pieces f (tail B phase)).trans
  rw [main]
  apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact add_le_add le_rfl (Real.sqrt_le_sqrt rest)

/-- A perfect phase-channel score forces exactly one retained dimension's
worth of probability, even if the record is later repaired locally. -/
theorem perfect [Nonempty I] (h : Normalized B) (unit : ∀ j i, ‖phase j i‖ = 1)
    (win : score B phase = 1) : retention B = 1 / (Fintype.card I : ℝ) := by
  let s := retention B
  let d : ℝ := Fintype.card I
  have pos : 0 < d := by unfold d; positivity
  have ds : 0 ≤ d - 1 := sub_nonneg.mpr (by
    unfold d
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  have low : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have more : 0 ≤ 1 - s := by
    change 0 ≤ 1 - retention B
    rw [← eq_sub_of_add_eq (split B h)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have v : d ≤ (√s + √(d-1) * √(1-s))^2 := by
    rw [← Real.sqrt_mul ds]
    simpa only [win, mul_one] using frontier B phase h unit
  have diff : (√(1-s) - √(d-1) * √s)^2 + (√s + √(d-1) * √(1-s))^2 = d := by
    rw [show ∀ a b c : ℝ, (a-b*c)^2 + (c+b*a)^2 = (1+b^2)*(a^2+c^2)
      from by intros; ring, Real.sq_sqrt ds, Real.sq_sqrt more, Real.sq_sqrt low]
    ring
  have z : √(1-s) - √(d-1)*√s = 0 := by
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (√(1-s) - √(d-1)*√s)]
  have y := congrArg (fun v : ℝ => v^2) (sub_eq_zero.mp z)
  dsimp only at y
  rw [mul_pow, Real.sq_sqrt ds, Real.sq_sqrt more, Real.sq_sqrt low] at y
  change s = 1 / d
  exact (eq_div_iff pos.ne').mpr (by linarith)

/-- The input's 1/√d is included in B. Equivalently, √d B has orthonormal
columns as a map from the clock to the report and new clock. -/
def Physical : Prop := ∀ i l,
  (∑ x, B x i * conj (B x l)) = if i = l then (Fintype.card I : ℂ)⁻¹ else 0

theorem normalized_of_physical [Nonempty I] (h : Physical B) : Normalized B := by
  have one (i : I) : (∑ x, ‖B x i‖ ^ 2) = (Fintype.card I : ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    simpa only [if_true, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h i i
  unfold Normalized
  rw [sum_comm]
  simp [one, Fintype.card_ne_zero]

section Construction
variable (U : I → I → ℂ) (a b : ℝ)

/-- The amplitude for retaining i is a. Each of the other d−1 labels has
amplitude b. The clock reader may choose either phase basis. -/
def kernel (k i : I) : ℝ := if k = i then a else b
def instrument (x : I × I) (i : I) : ℂ :=
  (kernel a b x.2 i : ℂ) * U x.1 i / (Fintype.card I : ℂ)

theorem kernel_sq (i : I) :
    ∑ k, (kernel a b k i) ^ 2 = a^2 + ((Fintype.card I : ℝ)-1) * b^2 := by
  have ne : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← add_sum_erase _ _ (mem_univ i)]
  have tail_eq : (∑ k ∈ univ.erase i, (kernel a b k i)^2) =
      ∑ _k ∈ univ.erase i, b^2 := by
    exact sum_congr rfl fun k m => by simp [kernel, (mem_erase.mp m).1]
  rw [tail_eq]
  simp [kernel, card_erase_of_mem, Nat.cast_sub ne]

theorem instrument_physical
    (cols : ∀ i l, (∑ j, U j i * conj (U j l)) = if i = l then (Fintype.card I : ℂ) else 0)
    (ball : a^2 + ((Fintype.card I : ℝ)-1) * b^2 = 1) :
    Physical (instrument U a b) := by
  intro i l
  have ne : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [Fintype.sum_prod_type, sum_comm]
  have fixed (k : I) : (∑ j, instrument U a b (j,k) i * conj (instrument U a b (j,k) l)) =
      ((kernel a b k i : ℂ) * (kernel a b k l : ℂ) / (Fintype.card I : ℂ)^2) *
      (if i = l then (Fintype.card I : ℂ) else 0) := by
    rw [← cols i l, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [instrument, map_div₀, map_mul, map_natCast, Complex.conj_ofReal]
    ring
  simp_rw [fixed]
  by_cases h : i = l
  · subst l
    have ks : (∑ k, (kernel a b k i : ℂ)^2) = 1 := by
      exact_mod_cast (kernel_sq a b i).trans ball
    simp only [if_true, ← pow_two, div_eq_mul_inv, ← sum_mul, ks]
    field_simp
  · simp [h]

theorem instrument_retention [Nonempty I] (unit : ∀ j i, ‖U j i‖ = 1) :
    retention (instrument U a b) = a^2 := by
  have ne : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [retention, instrument, kernel, if_true, norm_div, norm_mul, unit, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, div_pow, sq_abs,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp

theorem instrument_score [Nonempty I] (unit : ∀ j i, ‖U j i‖ = 1) :
    Fintype.card I * score (instrument U a b) U = (a + ((Fintype.card I : ℝ)-1)*b)^2 := by
  have ne : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have p : 1 ≤ Fintype.card I := Fintype.card_pos
  have amp (x : I × I) : (∑ i, conj (U x.1 i) * instrument U a b x i) =
      (((a + ((Fintype.card I : ℝ)-1)*b) / (Fintype.card I : ℝ) : ℝ) : ℂ) := by
    have sumK : (∑ i, kernel a b x.2 i) = a + ((Fintype.card I : ℝ)-1)*b := by
      rw [← add_sum_erase _ _ (mem_univ x.2)]
      have tail_eq : (∑ i ∈ univ.erase x.2, kernel a b x.2 i) =
          ∑ _i ∈ univ.erase x.2, b := by
        exact sum_congr rfl fun i m => by simp [kernel, (mem_erase.mp m).1.symm]
      rw [tail_eq]
      simp [kernel, card_erase_of_mem, Nat.cast_sub p]
    rw [← sumK, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    have w : U x.1 i * conj (U x.1 i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit, one_pow, Complex.ofReal_one]
    unfold instrument
    rw [← mul_div_assoc, ← mul_assoc, mul_comm (conj _), mul_assoc,
      mul_comm (conj _), w, mul_one, div_eq_mul_inv]
  rw [score, mul_div_cancel₀ _ ne]
  simp only [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- Every point of the frontier is attainable by a clock-only isometry if
the reported phases form a complex Hadamard matrix. No postselection. -/
theorem attain (hd : 2 ≤ Fintype.card I)
    (unit : ∀ j i, ‖U j i‖ = 1)
    (cols : ∀ i l, (∑ j, U j i * conj (U j l)) = if i = l then (Fintype.card I : ℂ) else 0)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ D : I × I → I → ℂ, Physical D ∧ Normalized D ∧ retention D = s ∧
      Fintype.card I * score D U =
      (√s + √(((Fintype.card I : ℝ) - 1) * (1-s))) ^ 2 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hd)
  let r := (Fintype.card I : ℝ) - 1
  have pos : 0 < r := sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card I from hd))
  have gap : 0 ≤ 1 - s := sub_nonneg.mpr ht
  let t := √((1-s)/r)
  have t2 : t^2 = (1-s)/r := Real.sq_sqrt (div_nonneg gap pos.le)
  have eq : (√s)^2 + r*t^2 = 1 := by
    rw [t2, mul_div_cancel₀ _ pos.ne', Real.sq_sqrt hs]
    ring
  have amp : r*t = √(r*(1-s)) := by
    rw [← Real.sqrt_sq (mul_nonneg pos.le (show 0 ≤ t from Real.sqrt_nonneg _)),
      mul_pow, t2, sq, mul_assoc, mul_div_cancel₀ _ pos.ne']
  have phys := instrument_physical U (√s) t cols eq
  refine ⟨instrument U (√s) t, phys, normalized_of_physical _ phys, ?_, ?_⟩
  · rw [instrument_retention _ _ _ unit, Real.sq_sqrt hs]
  · rw [instrument_score _ _ _ unit, amp]

end Construction

/-- The two separate, unconditional tests have a dimension-dependent
combined ceiling. The proof is a supporting line of the exact frontier. -/
theorem sum_bound [Nonempty I] (h : Normalized B) (unit : ∀ j i, ‖phase j i‖ = 1) :
    retention B + score B phase ≤ 1 + 1 / √(Fintype.card I : ℝ) := by
  let s := retention B
  let d : ℝ := Fintype.card I
  have pos : 0 < d := by unfold d; positivity
  have ds : 0 ≤ d - 1 := sub_nonneg.mpr (by
    unfold d
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  have low : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have more : 0 ≤ 1 - s := by
    change 0 ≤ 1 - retention B
    rw [← eq_sub_of_add_eq (split B h)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have v : d * score B phase ≤ (√s + √(d-1) * √(1-s))^2 := by
    rw [← Real.sqrt_mul ds]
    exact frontier B phase h unit
  have bound : (√s + √(d-1) * √(1-s))^2 ≤ d + √d - d*s := by
    have aux (c m x y : ℝ) (hc : 0 ≤ c) (cd : c^2=d) (hm : m^2=d-1)
        (hx : x^2=s) (hy : y^2=1-s) :
        (x + m*y)^2 ≤ d + c - d*s := by
      apply (mul_le_mul_iff_right₀ (show 0 < c+1 by linarith)).mp
      have identity :
          (c+1) * (d + c - d*s) - (c+1) * (x + m*y)^2 =
            (m*x - (c+1)*y)^2 := by
        rw [add_sq, sub_sq, mul_pow, mul_pow, mul_pow, hm, hx, hy]
        ring_nf
        simp only [cd]
        ring
      linarith only [identity, sq_nonneg (m*x - (c+1)*y)]
    exact aux _ _ _ _ (Real.sqrt_nonneg _) (Real.sq_sqrt pos.le) (Real.sq_sqrt ds)
      (Real.sq_sqrt low) (Real.sq_sqrt more)
  have eq : d * (1 + 1 / √d) = d + √d := by
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one, ← Real.sq_sqrt pos.le]
    rw [Real.sqrt_sq (Real.sqrt_nonneg d), sq, mul_div_cancel_right₀ _ (by positivity)]
  change s + score B phase ≤ 1 + 1 / √d
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [eq]
  linarith only [v,bound]

/-- On a four-label clock, a randomly chosen test cannot beat 75% on
average when the two tests have equal probability. -/
theorem four_limit (D : J × Fin 4 → Fin 4 → ℂ) (U : J → Fin 4 → ℂ)
    (h : Normalized D) (unit : ∀ j i, ‖U j i‖ = 1) :
    (retention D + score D U)/2 ≤ 3/4 := by
  have p := sum_bound D U h unit
  have four : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [four] at p
  linarith

theorem four_balance (U : Fin 4 → Fin 4 → ℂ)
    (unit : ∀ j i, ‖U j i‖ = 1)
    (cols : ∀ i l, (∑ j, U j i * conj (U j l)) = if i = l then (4 : ℂ) else 0) :
    ∃ D : Fin 4 × Fin 4 → Fin 4 → ℂ, Physical D ∧ Normalized D ∧
      retention D = 3/4 ∧ score D U = 3/4 := by
  obtain ⟨D, phys, h, ret, win⟩ := attain U (by simp) unit
    (by simpa using cols) (3/4) (by norm_num) (by norm_num)
  refine ⟨D, phys, h, ret, ?_⟩
  norm_num at win
  have val : (√(3/4:ℝ) + √(3/4:ℝ))^2 = 3 := by
    rw [← two_mul, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]
    norm_num
  norm_num at val
  linarith

end ClockNetwork.PassageSector
