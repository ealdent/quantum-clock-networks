import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Real Set Finset
namespace SpectralSplit

def F (x : ℝ) := -x * log x / (1-x)
def D (x : ℝ) := (x-1-log x)/(1-x)^2

theorem logAux (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    x - 1/x - 2 * log x ≤ 0 := by
  let f := fun y : ℝ => y - 1/y - 2 * log y
  have diff (y : ℝ) (hy : 0 < y) : HasDerivAt f ((1-1/y)^2) y := by
    have dy := hasDerivAt_id' y
    convert (dy.sub ((hasDerivAt_const y (1:ℝ)).div dy hy.ne')).sub
        ((dy.log hy.ne').const_mul 2) using 1
    field_simp
    ring
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (f := f) (f' := fun y => (1-1/y)^2)
    (fun y hy => (diff y hy).continuousAt.continuousWithinAt)
    (fun y hy => (diff y (interior_subset hy)).hasDerivWithinAt)
    (fun _ _ => sq_nonneg _)
  have q := h hx (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) h1.le
  simpa [f] using q

theorem D_antitone : AntitoneOn D (Ioo 0 1) := by
  have diff (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt D ((x - 1/x - 2 * log x)/(1-x)^3) x := by
    have h := hx.1
    have p := sub_pos.mpr hx.2
    have dx := hasDerivAt_id' x
    convert (((dx.sub_const 1).sub (dx.log h.ne')).div
      ((dx.const_sub 1).pow 2) (pow_ne_zero 2 p.ne')) using 1
    simp only [Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo (0:ℝ) 1)
    (f' := fun x => (x - 1/x - 2 * log x)/(1-x)^3)
    (fun y hy => (diff y hy).continuousAt.continuousWithinAt)
    (fun y hy => (diff y (interior_subset hy)).hasDerivWithinAt)
  intro y hy
  have h : y ∈ Ioo (0:ℝ) 1 := interior_subset hy
  exact div_nonpos_of_nonpos_of_nonneg (logAux y h.1 h.2)
     (pow_nonneg (sub_nonneg.mpr h.2.le) _)

theorem tangent (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    F x ≤ log 2 + (4 * log 2 - 2) * (x - 1/2) := by
  let g := fun y => F y - D (1/2) * y
  have diff (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (D y - D (1/2)) y := by
    have h := hy.1
    have p := sub_pos.mpr hy.2
    have dy := hasDerivAt_id' y
    have df : HasDerivAt F (D y) y := by
      convert ((dy.neg.mul (dy.log h.ne')).div (dy.const_sub 1) p.ne') using 1
      unfold D
      simp only [Pi.neg_apply, Pi.mul_apply]
      field_simp
      ring
    simpa [g] using df.sub (dy.const_mul (D (1/2)))
  have mid : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have key : g x ≤ g (1/2) := by
    rcases le_total x (1/2) with l|l
    · have sub : Icc x (1/2) ⊆ Ioo (0:ℝ) 1 :=
        fun _ h => ⟨hx.trans_le h.1, h.2.trans_lt mid.2⟩
      have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x (1/2))
        (f' := fun y => D y - D (1/2))
        (fun y hy => (diff y (sub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (diff y (sub (interior_subset hy))).hasDerivWithinAt)
        (fun _ hy => sub_nonneg.mpr (D_antitone (sub (interior_subset hy)) mid
          (show _ ∈ Icc x (1/2) from interior_subset hy).2))
      exact h (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
    · have sub : Icc (1/2) x ⊆ Ioo (0:ℝ) 1 :=
        fun _ h => ⟨mid.1.trans_le h.1, h.2.trans_lt h1⟩
      have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1/2) x)
        (f' := fun y => D y - D (1/2))
        (fun y hy => (diff y (sub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (diff y (sub (interior_subset hy))).hasDerivWithinAt)
        (fun _ hy => sub_nonpos.mpr (D_antitone mid (sub (interior_subset hy))
          (show _ ∈ Icc (1/2) x from interior_subset hy).1))
      exact h (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  have d : D (1/2) = 4 * log 2 - 2 := by
    unfold D
    rw [one_div,log_inv]; ring
  have f : F (1/2) = log 2 := by
    unfold F
    rw [one_div,log_inv]; ring
  dsimp only [g] at key
  rw [d,f] at key
  linarith

theorem pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    x * y * (F x + F y) ≤ x * y * (2 * log 2) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rcases hy.eq_or_lt with e|e
  · simp [← e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p : 0 ≤ 4 * log 2 - 2 := by
    have a := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at a
    linarith
  linarith [tangent x h (by linarith), tangent y e (by linarith),
    mul_nonneg p (sub_nonneg.mpr hs)]

variable {ι : Type*} [Fintype ι]

/-- A universal finite distribution inequality for the entropy of squared masses. -/
theorem split_bound (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) :
    ∑ i, -(b i)^2 * log (b i) ≤ (1 - ∑ i, (b i)^2) * log 2 := by
  classical
  let w := fun (i j : ι) => if i = j then 0 else b i * b j
  have ws (i : ι) : ∑ j, w i j = b i * (1 - b i) := by
    have eq : ∀ j, w i j = b i * b j - (if i = j then b i^2 else 0) := by
      intro j
      unfold w
      split
      · subst j; ring
      · ring
    simp_rw [eq, sum_sub_distrib, ← Finset.mul_sum, hs]
    simp
    ring
  have wF (i : ι) : (∑ j, w i j * F (b i)) = -(b i)^2 * log (b i) := by
    rw [← Finset.sum_mul,ws]
    by_cases e : 1-b i = 0
    · rw [show b i = 1 by linarith]; simp
    unfold F
    field_simp
  have symm : (∑ i, ∑ j, w i j * F (b j)) = (∑ i, ∑ j, w i j * F (b i)) := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    unfold w
    rw [show j = i ↔ i = j from eq_comm,mul_comm (b j) (b i)]
  have bound : ∀ i j, w i j * (F (b i) + F (b j)) ≤ w i j * (2 * log 2) := by
    intro i j
    by_cases h : i = j
    · simp [w,h]
    simp only [w, if_neg h]
    apply pair _ _ (hb i) (hb j)
    have hh := sum_le_sum_of_subset_of_nonneg
      (s := ({i,j}:Finset ι)) (t := univ) (subset_univ _)
      (f := b) (fun k _ _ => hb k)
    simpa [h,hs] using hh
  have t := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => bound i j))
  simp_rw [mul_add, sum_add_distrib] at t
  rw [symm] at t
  simp_rw [wF, ← Finset.sum_mul, ws] at t
  have hsum : (∑ i, b i * (1 - b i)) = 1 - ∑ i, b i ^ 2 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hs, pow_two]
  rw [hsum] at t
  linarith


theorem split_jensen (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (t : ℝ) (ht : 0 < t) (htb : ∑ i, (b i)^2 = t) :
    (∑ i, -(b i)^2 * log (b i)) ≤ -t * log t := by
  have aux (i : ι) : -(b i)^2 * log (b i) ≤
      b i * t - (b i)^2 * (1 + log t) := by
    rcases (hb i).eq_or_lt with h|h
    · simp [← h]
    have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht h))
      (sq_nonneg (b i))
    rw [log_div ht.ne' h.ne', mul_sub ((b i)^2) (t / b i),
      show b i ^ 2 * (t / b i) = b i * t by field_simp] at k
    linarith
  have p := sum_le_sum (s:=univ) (fun i _ => aux i)
  rw [sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs, htb] at p
  linarith

def value (a t u : ℝ) := (1+a*t)*log (1+a*t) - a*t*log a + 2*a*u

theorem chord (a t u B : ℝ) (ha : 0 < a) (l : 1/2 ≤ t) (r : t ≤ 1)
    (hu : u ≤ (1-t)*log 2)
    (h1 : value a 1 0 ≤ (1+a)*B)
    (h2 : value a (1/2) (log 2/2) ≤ (1+a/2)*B) :
    value a t u ≤ (1+a*t)*B := by
  have bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * log y ≤ x * log x + y - x := by
    have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at q
    linarith
  have p : 0 < t := by linarith
  have a₁ := bound (1+a) (1+a*t) (by positivity) (by positivity)
  have a₂ := bound (1+a/2) (1+a*t) (by positivity) (by positivity)
  have w₁ : 0 ≤ 2*t-1 := by linarith
  have w₂ : 0 ≤ 2-2*t := by linarith
  unfold value at *
  rw [mul_one] at h1
  rw [show a * (1/2) = a/2 by ring] at h2
  linarith only [mul_le_mul_of_nonneg_left h1 w₁, mul_le_mul_of_nonneg_left h2 w₂,
    mul_le_mul_of_nonneg_left a₁ w₁, mul_le_mul_of_nonneg_left a₂ w₂,
    mul_le_mul_of_nonneg_left hu ha.le]

theorem sparse (a t u B : ℝ) (ha : 0 < a) (l : 0 < t) (r : t ≤ 1/2)
    (scale : log a - 2 * log 2 ≤ -(1+a))
    (hu : u ≤ -t * log t)
    (h2 : value a (1/2) (log 2/2) ≤ (1+a/2)*B) :
    value a t u ≤ (1+a*t)*B := by
  have b : 0 < 1+a/2 := by positivity
  have c : 0 < 1+a*t := by positivity
  have z := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos c b)) b.le
  rw [log_div c.ne' b.ne', mul_sub _ ((1+a*t)/_),mul_div_cancel₀ _ b.ne'] at z
  have v := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) l)) l.le
  rw [log_div (by norm_num) l.ne',mul_sub t ((1/2)/_),mul_div_cancel₀ _ l.ne',
    one_div,log_inv] at v
  apply le_of_mul_le_mul_left _ b
  have w := sub_nonneg.mpr r
  unfold value at *
  rw [show a * (1/2) = a/2 by ring] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 c.le,
    mul_le_mul_of_nonneg_left z c.le,
    mul_le_mul_of_nonneg_left v (mul_nonneg ha.le b.le),
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha.le b.le),
    mul_le_mul_of_nonneg_left scale (mul_nonneg ha.le w),
    mul_nonneg (mul_nonneg (sq_nonneg a) l.le) w]

/-- If a is the square of the sum of the tail singular values divided by the
largest singular value, and b their normalized distribution, then this is the
entropy bound with only two scalar comparisons still needed. -/
theorem entropy (a B : ℝ) (ha : 0 < a)
    (scale : log a - 2 * log 2 ≤ -(1+a))
    (h1 : value a 1 0 ≤ (1+a)*B)
    (h2 : value a (1/2) (log 2/2) ≤ (1+a/2)*B)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) :
    let t := ∑ i, (b i)^2
    let u := ∑ i, -(b i)^2 * log (b i)
    value a t u / (1+a*t) ≤ B := by
  intro t u
  have ht : 0 < t := by
    by_contra! he
    have hzero : ∀ i, b i = 0 := by
      intro i
      have p : (b i)^2 ≤ t := single_le_sum
        (f:=fun j => (b j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp [hzero] at hs
  have ht' : t ≤ 1 := by
    conv_rhs => rw [← hs]
    apply sum_le_sum
    intro i hi
    have q := (single_le_sum (f := b) (fun j _ => hb j) hi).trans_eq hs
    nlinarith [hb i]
  rw [div_le_iff₀ (by positivity : 0 < 1 + a*t),mul_comm B]
  rcases le_total t (1/2) with h|h
  · exact sparse a t u B ha ht h scale (split_jensen b hb hs t ht rfl) h2
  · exact chord a t u B ha h ht' (split_bound b hb hs) h1 h2

theorem logLower (x : ℝ) (h : 1 ≤ x) : 2*(x-1)/(x+1) ≤ log x := by
  let f := fun y => log y - 2*(y-1)/(y+1)
  have diff (y : ℝ) (hy : 1 ≤ y) : HasDerivAt f ((y-1)^2/(y*(y+1)^2)) y := by
    have hpos : 0 < y := by linarith
    have dy := hasDerivAt_id' y
    convert (dy.log hpos.ne').sub ((((dy.sub_const 1).const_mul 2)).div
      (dy.add_const 1) (show y+1 ≠ 0 by positivity)) using 1
    field_simp
    ring
  have g := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1:ℝ))
    (f := f) (f' := fun y => (y-1)^2/(y*(y+1)^2))
    (fun y hy => (diff y hy).continuousAt.continuousWithinAt)
    (fun y hy => (diff y (interior_subset hy)).hasDerivWithinAt)
    (by
      intro y hy
      have p : 1 ≤ y := interior_subset hy
      have : 0 < y := by linarith
      positivity)
  have k : f 1 ≤ f x := g left_mem_Ici h h
  simpa [f] using k

theorem logTwo : log 2 ≤ 695/1000 := by
  have q := logAux (10/11) (by norm_num) (by norm_num)
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2*(10/11)^7)
  rw [log_mul (by norm_num) (by norm_num),log_pow] at h
  norm_num at q h
  linarith

theorem compare (a : ℝ) (ha : 0 < a) (h : a ≤ 49/100) :
    value a (1/2) (log 2/2) ≤ (1+a/2)*(value a 1 0/(1+a)) := by
  have v := logLower ((1+a)/(1+a/2)) (by
    rw [le_div_iff₀ (by positivity : 0 < 1+a/2)]; linarith)
  rw [log_div (by positivity) (by positivity),
     show 2*((1+a)/(1+a/2)-1)/((1+a)/(1+a/2)+1)=2*a/(4+3*a)
       by field_simp; ring] at v
  have step : 2*a/(4+3*a)*(1+a/2) ≥ a/2*(498/547) := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity : 0 < 4+3*a)]
    nlinarith
  have u := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) ha)
  rw [log_mul (by norm_num) ha.ne'] at u
  have w : 0 ≤ (1+a)*(498/547)-log a-2*(1+a)*log 2 := by
    linarith [mul_le_mul_of_nonneg_left logTwo
      (by positivity : 0 ≤ 1+2*a)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1+a)]
  unfold value
  rw [mul_one,show a*(1/2) = a/2 by ring]
  have sto := step.trans (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 1+a/2))
  linarith only [mul_nonneg ha.le w, mul_le_mul_of_nonneg_right sto
    (by positivity : 0 ≤ 1+a)]

/-- Entropy of the normalized spectrum (1, a b₁², ..., a bₙ²) is at most
the entropy of the normalized binary spectrum (1, a) for 0 < a ≤ 0.49. -/
theorem binary (a : ℝ) (ha : 0 < a) (h : a ≤ 49/100)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) :
    let t := ∑ i, (b i)^2
    let u := ∑ i, -(b i)^2 * log (b i)
    value a t u / (1+a*t) ≤ value a 1 0 / (1+a) := by
  have hlog := log_le_log ha (by linarith : a ≤ 1/2)
  rw [one_div,log_inv] at hlog
  have l := logLower 2 (by norm_num)
  have s : log a - 2 * log 2 ≤ -(1+a) := by linarith
  apply entropy a _ ha s _ (compare a ha h) b hb hs
  rw [mul_div_cancel₀ _ (by positivity : 1+a ≠ 0)]

#print axioms logLower
#print axioms logTwo
#print axioms compare
#print axioms binary
#print axioms sparse
#print axioms entropy
#print axioms logAux
#print axioms D_antitone
#print axioms tangent
#print axioms pair
#print axioms split_bound
#print axioms split_jensen
#print axioms chord
end SpectralSplit
