import Portrait
import Mathlib.Data.Finsupp.Order
import Mathlib.Analysis.Calculus.Deriv.Pow

/- **The means of all powers of the amplitudes.** There are finitely many waves, and each has a complex number as its amplitude. The weight is the bell curve of `Portrait.area`. The file finds the mean of every product of powers of the amplitudes and of their conjugates (`means`). It uses one rule (`parts`): under the mean, a factor `conj (z k)` does the same as the derivative along `z k`. -/
namespace Powers
open MeasureTheory Filter Topology Fading Portrait
open scoped ComplexConjugate Nat

variable {κ : Type*} [Fintype κ]

/-- A product of powers. -/
noncomputable def mon (n m : κ →₀ ℕ) (z : κ → ℂ) : ℂ := (∏ k, z k ^ n k) * ∏ k, conj (z k) ^ m k

theorem mon_flows (n m : κ →₀ ℕ) : Continuous (mon n m) := by unfold mon; fun_prop

/-- The number of all factors. -/
def degree (n m : κ →₀ ℕ) : ℕ := ∑ k, n k + ∑ k, m k

theorem mon_size (n m : κ →₀ ℕ) (z : κ → ℂ) : ‖mon n m z‖ ≤ ‖z‖ ^ degree n m := by
  rw [mon, norm_mul, norm_prod, norm_prod, degree, pow_add]
  have h : ∀ n : κ →₀ ℕ, ∏ k, ‖z k‖ ^ n k ≤ ‖z‖ ^ ∑ k, n k := fun n => by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z k) _
  simp only [norm_pow, RCLike.norm_conj]
  exact mul_le_mul (h n) (h m) (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-- The bell curve beats every power. -/
theorem beaten (N : ℕ) (z : κ → ℂ) : ‖z‖ ^ N * Real.exp (-square z) ≤ N ! * Real.exp 1 * Real.exp (-‖z‖) := by
  have a : ‖z‖ ^ N ≤ N ! * Real.exp ‖z‖ := by
    have := Real.pow_div_factorial_le_exp (‖z‖) (norm_nonneg _) N
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have b : Real.exp ‖z‖ * Real.exp (-square z) ≤ Real.exp 1 * Real.exp (-‖z‖) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [square_norm z, sq_nonneg (‖z‖ - 1)])
  calc _ ≤ N ! * Real.exp ‖z‖ * Real.exp (-square z) := mul_le_mul_of_nonneg_right a (Real.exp_nonneg _)
    _ = N ! * (Real.exp ‖z‖ * Real.exp (-square z)) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (by positivity)

/-- A product of powers with the bell curve as a factor. -/
noncomputable def held (n m : κ →₀ ℕ) (z : κ → ℂ) : ℂ := mon n m z * (Real.exp (-square z) : ℂ)

theorem held_flows (n m : κ →₀ ℕ) : Continuous (held n m) := (mon_flows n m).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp square_flows.neg))

theorem held_size (n m : κ →₀ ℕ) (z : κ → ℂ) : ‖held n m z‖ ≤ (degree n m)! * Real.exp 1 * Real.exp (-‖z‖) := by
  rw [held, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (mon_size n m z) (Real.exp_nonneg _)).trans (beaten _ z)

theorem held_integrable (n m : κ →₀ ℕ) : Integrable (held n m) := fast (held_flows n m) (held_size n m)

variable [DecidableEq κ]

/-- The part of the product that does not contain the wave `k`. -/
theorem mon_split (n m : κ →₀ ℕ) (k : κ) (z : κ → ℂ) : mon n m z = z k ^ n k * conj (z k) ^ m k * ((∏ j ∈ Finset.univ.erase k, z j ^ n j) * ∏ j ∈ Finset.univ.erase k, conj (z j) ^ m j) := by
  rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase Finset.univ (fun j => conj (z j) ^ m j) (Finset.mem_univ k)]
  ring

theorem mon_more (n m : κ →₀ ℕ) (k : κ) (z : κ → ℂ) : mon (n + Finsupp.single k 1) m z = z k * mon n m z := by
  rw [mon_split _ _ k, mon_split n m k]
  have h : ∀ j ∈ Finset.univ.erase k, z j ^ (n + Finsupp.single k 1 : κ →₀ ℕ) j = z j ^ n j := fun j hj => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [Finset.prod_congr rfl h, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
  ring

omit [DecidableEq κ] in
theorem mon_conj (n m : κ →₀ ℕ) (z : κ → ℂ) : conj (mon n m z) = mon m n z := by
  simp only [mon, map_mul, map_prod, map_pow, Complex.conj_conj]
  rw [mul_comm]

theorem mon_more' (n m : κ →₀ ℕ) (k : κ) (z : κ → ℂ) : mon n (m + Finsupp.single k 1) z = conj (z k) * mon n m z := by
  rw [← mon_conj, mon_more, map_mul, mon_conj]

/-- A step of one amplitude. -/
def one (k : κ) (u : ℂ) : κ → ℂ := Pi.single k u

omit [Fintype κ] in
theorem one_same (k : κ) (u : ℂ) : one k u k = u := Pi.single_eq_same _ _
omit [Fintype κ] in
theorem one_other {j k : κ} (h : j ≠ k) (u : ℂ) : one k u j = 0 := Pi.single_eq_of_ne h _

theorem square_moves (k : κ) (u : ℂ) (z : κ → ℂ) (s : ℝ) : square (z + s • one k u) = ‖z k + s * u‖ ^ 2 + ∑ j ∈ Finset.univ.erase k, ‖z j‖ ^ 2 := by
  rw [square, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.smul_apply, one_same, Complex.real_smul]
  · exact Finset.sum_congr rfl fun j hj => by rw [Pi.add_apply, Pi.smul_apply, one_other (Finset.ne_of_mem_erase hj), smul_zero, add_zero]

/-- How the product changes if one amplitude is moved. -/
theorem held_moves (n m : κ →₀ ℕ) (k : κ) (u : ℂ) (z : κ → ℂ) : HasDerivAt (fun s : ℝ => held n m (z + s • one k u))
    (u * (n k * held (n - Finsupp.single k 1) m z) + conj u * (m k * held n (m - Finsupp.single k 1) z) - (u * conj (z k) + conj u * z k) * held n m z) 0 := by
  set r : ℂ := ((∏ j ∈ Finset.univ.erase k, z j ^ n j) * ∏ j ∈ Finset.univ.erase k, conj (z j) ^ m j) with hr
  set q : ℝ := ∑ j ∈ Finset.univ.erase k, ‖z j‖ ^ 2 with hq
  have shape : ∀ s : ℝ, held n m (z + s • one k u) = (z k + s * u) ^ n k * (conj (z k) + s * conj u) ^ m k * r * Complex.exp (-((z k + s * u) * (conj (z k) + s * conj u) + q)) := fun s => by
    rw [held, mon_split n m k, square_moves]
    have e : ∀ j ∈ Finset.univ.erase k, (z + s • one k u) j = z j := fun j hj => by rw [Pi.add_apply, Pi.smul_apply, one_other (Finset.ne_of_mem_erase hj), smul_zero, add_zero]
    have e1 : ∏ j ∈ Finset.univ.erase k, (z + s • one k u) j ^ n j = ∏ j ∈ Finset.univ.erase k, z j ^ n j := Finset.prod_congr rfl fun j hj => by rw [e j hj]
    have e2 : ∏ j ∈ Finset.univ.erase k, conj ((z + s • one k u) j) ^ m j = ∏ j ∈ Finset.univ.erase k, conj (z j) ^ m j := Finset.prod_congr rfl fun j hj => by rw [e j hj]
    rw [e1, e2, ← hr]
    have a : (z + s • one k u) k = z k + s * u := by rw [Pi.add_apply, Pi.smul_apply, one_same, Complex.real_smul]
    have b : conj (z k + s * u) = conj (z k) + s * conj u := by simp
    have c : (Real.exp (-(‖z k + s * u‖ ^ 2 + q)) : ℂ) = Complex.exp (-((z k + s * u) * (conj (z k) + s * conj u) + q)) := by
      rw [← b, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [a, b, c]
  have d1 : HasDerivAt (fun s : ℝ => z k + s * u) u 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add (z k)
  have d2 : HasDerivAt (fun s : ℝ => conj (z k) + s * conj u) (conj u) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (conj u)).const_add (conj (z k))
  have d := (((d1.pow (n k)).mul (d2.pow (m k))).mul_const r).mul (((d1.mul d2).add_const (q : ℂ)).neg.cexp)
  have lower : ∀ j ∈ Finset.univ.erase k, (z j) ^ (n - Finsupp.single k 1 : κ →₀ ℕ) j = z j ^ n j := fun j hj => by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), tsub_zero]
  have lower' : ∀ j ∈ Finset.univ.erase k, conj (z j) ^ (m - Finsupp.single k 1 : κ →₀ ℕ) j = conj (z j) ^ m j := fun j hj => by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), tsub_zero]
  have sq : square z = ‖z k‖ ^ 2 + q := by rw [square, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have ex : (Real.exp (-square z) : ℂ) = Complex.exp (-(z k * conj (z k) + q)) := by
    rw [sq, Complex.ofReal_exp, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  refine (d.congr_of_eventuallyEq (Eventually.of_forall shape)).congr_deriv ?_
  rw [held, held, held, mon_split n m k, mon_split _ m k, mon_split n _ k, Finset.prod_congr rfl lower, Finset.prod_congr rfl lower', ex, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← hr]
  ring

omit [DecidableEq κ] in
/-- The integral of a derivative that is a sum of four terms. -/
theorem slope {g a b c d : (κ → ℂ) → ℂ} {x y u w : ℂ} {v : κ → ℂ} {G A B C D : ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ia : Integrable a) (ib : Integrable b) (ic : Integrable c) (id : Integrable d) (cg : Continuous g)
    (hg : ∀ z, ‖g z‖ ≤ G * Real.exp (-‖z‖)) (ha : ∀ z, ‖a z‖ ≤ A * Real.exp (-‖z‖)) (hb : ∀ z, ‖b z‖ ≤ B * Real.exp (-‖z‖)) (hc : ∀ z, ‖c z‖ ≤ C * Real.exp (-‖z‖)) (hd : ∀ z, ‖d z‖ ≤ D * Real.exp (-‖z‖))
    (G0 : 0 ≤ G) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (C0 : 0 ≤ C) (D0 : 0 ≤ D)
    (moves : ∀ z, HasDerivAt (fun s : ℝ => g (z + s • v)) (u * (x * a z) + w * (y * b z) - (u * c z + w * d z)) 0) :
    u * (x * ∫ z, a z) + w * (y * ∫ z, b z) - (u * (∫ z, c z) + w * ∫ z, d z) = 0 := by
  have f := flat moves cg (A := G + (‖x‖ * A + ‖y‖ * B + (C + D))) (fun z => (hg z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _))) fun z => by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_mul, hu, hw, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (ha z) (norm_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left (hb z) (norm_nonneg y)
    have h5 := mul_nonneg G0 (Real.exp_nonneg (-‖z‖))
    calc _ ≤ ‖x‖ * (A * Real.exp (-‖z‖)) + ‖y‖ * (B * Real.exp (-‖z‖)) + (C * Real.exp (-‖z‖) + D * Real.exp (-‖z‖)) := add_le_add (add_le_add h1 h2) (add_le_add (hc z) (hd z))
      _ ≤ G * Real.exp (-‖z‖) + (‖x‖ * (A * Real.exp (-‖z‖)) + ‖y‖ * (B * Real.exp (-‖z‖)) + (C * Real.exp (-‖z‖) + D * Real.exp (-‖z‖))) := le_add_of_nonneg_left h5
      _ = _ := by ring
  have i1 := (ia.const_mul x).const_mul u
  have i2 := (ib.const_mul y).const_mul w
  have e := (integral_sub (i1.add i2) ((ic.const_mul u).add (id.const_mul w))).trans (congrArg₂ (· - ·) (integral_add i1 i2) (integral_add (ic.const_mul u) (id.const_mul w)))
  simp only [integral_const_mul] at e
  exact e.symm.trans f

/-- **The rule.** Under the mean, the factor `conj (z k)` does the same as the derivative along `z k`. -/
theorem parts (n m : κ →₀ ℕ) (k : κ) : ∫ z, held n (m + Finsupp.single k 1) z = n k * ∫ z, held (n - Finsupp.single k 1) m z := by
  have more : ∀ z, held n (m + Finsupp.single k 1) z = conj (z k) * held n m z := fun z => by rw [held, held, mon_more', mul_assoc]
  have more' : ∀ z, held (n + Finsupp.single k 1) m z = z k * held n m z := fun z => by rw [held, held, mon_more, mul_assoc]
  have go : ∀ u : ℂ, ‖u‖ = 1 → u * (n k * ∫ z, held (n - Finsupp.single k 1) m z) + conj u * (m k * ∫ z, held n (m - Finsupp.single k 1) z) - (u * (∫ z, held n (m + Finsupp.single k 1) z) + conj u * ∫ z, held (n + Finsupp.single k 1) m z) = 0 := fun u hu =>
    slope hu (by rw [RCLike.norm_conj, hu]) (held_integrable _ _) (held_integrable _ _) (held_integrable _ _) (held_integrable _ _) (held_flows n m) (held_size _ _) (held_size _ _) (held_size _ _) (held_size _ _) (held_size _ _)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) fun z => (held_moves n m k u z).congr_deriv (by rw [more, more']; ring)
  have a := go 1 norm_one
  have b := go Complex.I Complex.norm_I
  rw [map_one] at a
  rw [Complex.conj_I] at b
  generalize (∫ z, held (n - Finsupp.single k 1) m z) = p at *
  generalize (∫ z, held n (m - Finsupp.single k 1) z) = q at *
  generalize (∫ z, held n (m + Finsupp.single k 1) z) = p' at *
  generalize (∫ z, held (n + Finsupp.single k 1) m z) = q' at *
  linear_combination (-1 / 2 : ℂ) * a + (Complex.I / 2) * b + (-1 / 2) * (n k * p - m k * q - p' + q') * Complex.I_sq

/-- The size of a product of powers: the product of all factorials. -/
def many (n : κ →₀ ℕ) : ℕ := ∏ k, (n k)!

omit [DecidableEq κ] in
theorem many_pos (n : κ →₀ ℕ) : 0 < many n := Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem many_more (n : κ →₀ ℕ) (k : κ) : many (n + Finsupp.single k 1) = (n k + 1) * many n := by
  rw [many, many, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase (f := fun k => (n k)!) _ (Finset.mem_univ k), Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

omit [DecidableEq κ] in
theorem held_conj (n m : κ →₀ ℕ) (z : κ → ℂ) : conj (held n m z) = held m n z := by
  rw [held, held, map_mul, mon_conj, Complex.conj_ofReal]

omit [DecidableEq κ] in
theorem held_flip (n m : κ →₀ ℕ) : ∫ z, held n m z = conj (∫ z, held m n z) := by
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun z => (held_conj m n z).symm)

omit [DecidableEq κ] in
theorem held_zero : ∫ z, held (0 : κ →₀ ℕ) 0 z = (mass κ : ℂ) := by
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_ofReal (f := fun z : κ → ℂ => Real.exp (-square z)))
  simp [held, mon]

omit [Fintype κ] [DecidableEq κ] in
theorem take_one {n : κ →₀ ℕ} {k : κ} (h : n k ≠ 0) : n - Finsupp.single k 1 + Finsupp.single k 1 = n :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))

/-- **The means of all powers.** -/
theorem means (n m : κ →₀ ℕ) : ∫ z, held n m z = if n = m then (many n : ℂ) * mass κ else 0 := by
  have empty : ∀ n : κ →₀ ℕ, ∫ z, held n 0 z = if n = 0 then (many n : ℂ) * mass κ else 0 := fun n => by
    split_ifs with h
    · subst h
      simp [held_zero, many]
    · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp h
      rw [Finsupp.zero_apply] at hk
      rw [held_flip, ← take_one hk, parts, Finsupp.zero_apply, Nat.cast_zero, zero_mul, map_zero]
  induction h : ∑ k, m k generalizing n m with
  | zero =>
    have : m = 0 := Finsupp.ext fun k => (Finset.sum_eq_zero_iff.mp h) k (Finset.mem_univ k)
    rw [this]
    exact empty n
  | succ N ih =>
    obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
      by_contra no
      push_neg at no
      simp [no] at h
    have hm := take_one hk
    have hs : ∑ j, (m - Finsupp.single k 1 : κ →₀ ℕ) j = N := by
      have := congrArg (fun m : κ →₀ ℕ => ∑ j, m j) hm
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, h] at this
      omega
    rw [← hm, parts, ih _ _ hs]
    by_cases hn : n k = 0
    · have ne : n ≠ m - Finsupp.single k 1 + Finsupp.single k 1 := fun e => by
        have := congrArg (fun n : κ →₀ ℕ => n k) e
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hn] at this
        omega
      rw [if_neg ne, hn, Nat.cast_zero, zero_mul]
    · have hn' := take_one hn
      by_cases e : n - Finsupp.single k 1 = m - Finsupp.single k 1
      · have e' : n = m - Finsupp.single k 1 + Finsupp.single k 1 := by rw [← e, hn']
        rw [if_pos e, if_pos e']
        conv_rhs => rw [← hn', many_more]
        have : (n - Finsupp.single k 1 : κ →₀ ℕ) k + 1 = n k := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [this]
        push_cast
        ring
      · have e' : n ≠ m - Finsupp.single k 1 + Finsupp.single k 1 := fun h => e (by rw [h, add_tsub_cancel_right])
        rw [if_neg e, if_neg e', mul_zero]

#print axioms mon_flows
#print axioms mon_size
#print axioms beaten
#print axioms held_flows
#print axioms held_size
#print axioms held_integrable
#print axioms mon_split
#print axioms mon_more
#print axioms mon_conj
#print axioms mon_more'
#print axioms one_same
#print axioms one_other
#print axioms square_moves
#print axioms held_moves
#print axioms slope
#print axioms parts
#print axioms many_pos
#print axioms many_more
#print axioms held_conj
#print axioms held_flip
#print axioms held_zero
#print axioms take_one
#print axioms means
end Powers
