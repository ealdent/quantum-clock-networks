import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace RecordedChoice

/-- p,q are report probability amplitudes. u,v are the components of
    the tested state along the two orthogonal normalized calibration rays. -/
theorem sector (p q u v α β t : ℝ) (norm : u^2+v^2 ≤ p^2) (ht : 0 ≤ t)
    (support : t^2 = p^2*((α*p)^2+(β*q)^2)) :
    α*p*u + β*q*v ≤ t := by
  have n := mul_le_mul_of_nonneg_right norm (add_nonneg (sq_nonneg (α*p)) (sq_nonneg (β*q)))
  have s : (α*p*u + β*q*v)^2 ≤ t^2 := by
    rw [support]
    nlinarith only [n, sq_nonneg (α*p*v - β*q*u)]
  nlinarith only [s,ht]

theorem support_function {I : Type} [Fintype I]
    (p q u v t : I → ℝ) (α β : ℝ)
    (norm : ∀ i, (u i)^2 + (v i)^2 ≤ (p i)^2)
    (ht : ∀ i, 0 ≤ t i)
    (support : ∀ i, (t i)^2 = (p i)^2*((α*p i)^2+(β*q i)^2)) :
    α*(∑ i, p i*u i) + β*(∑ i, q i*v i) ≤ ∑ i, t i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  rw [← mul_assoc, ← mul_assoc]
  exact sector _ _ _ _ _ _ _ (norm i) (ht i) (support i)

/-- A controlled real reflection attains each supporting line. -/
theorem saturate (p q α β d : ℝ) (pos : d ≠ 0)
    (size : d^2 = (α*p)^2 + (β*q)^2) :
    (α*p/d)^2 + (β*q/d)^2 = 1 ∧
    α*p*(p*(α*p/d)) + β*q*(p*(β*q/d)) = p*d := by
  constructor
  · rw [div_pow,div_pow,← add_div,← size,div_self (pow_ne_zero _ pos)]
  · field_simp
    nlinarith only [congrArg (fun x => p*x) size]

theorem reflected (r s a b : ℝ) (h : r^2+s^2=1) :
    r*(r*a+s*b)+s*(s*a-r*b)=a ∧
    s*(r*a+s*b)-r*(s*a-r*b)=b := by
  constructor
  · nlinarith only [congrArg (fun x => x*a) h]
  · nlinarith only [congrArg (fun x => x*b) h]

theorem binary_disk (p q u v : ℝ) (a : p^2+q^2=1) (b : u^2+v^2=1) :
    (p*u+q*v)^2+(p^2-u^2)^2 ≤ 1 := by
  have id : (p*u+q*v)^2+(p*v-q*u)^2=1 := by
    calc
      _ = (p^2+q^2)*(u^2+v^2) := by ring
      _ = 1 := by rw [a,b,one_mul]
  have prod : p^2-u^2=(p*v-q*u)*(p*v+q*u) := by
    rw [mul_comm (p*v-q*u), ← sq_sub_sq, mul_pow, mul_pow]
    nlinarith only [congrArg (fun x => x*u^2) a, congrArg (fun x => p^2*x) b]
  have aux : (p*v+q*u)^2 ≤ 1 := by
    have h : (p*v+q*u)^2+(p*u-q*v)^2=(p^2+q^2)*(u^2+v^2) := by ring
    rw [a,b,one_mul] at h
    linarith only [h,sq_nonneg (p*u-q*v)]
  rw [prod,mul_pow]
  nlinarith only [id,mul_le_mul_of_nonneg_left aux (sq_nonneg (p*v-q*u))]

/-- Mass b transferred among the accepted alternatives forces failure
    if even one outside event has different probabilities. -/
theorem leakage (p q r s b t good : ℝ)
    (a : p^2+q^2=1) (c : r^2+s^2=1)
    (mix : r^2=(1-b)*p^2+b*t)
    (nonneg : 0 ≤ good) (keep : good ≤ p*r+q*s) :
    (b*(p^2-t))^2 ≤ 1-good^2 := by
  have h := binary_disk p q r s a c
  rw [show p^2-r^2 = b*(p^2-t) by rw [mix]; ring] at h
  linarith only [h,pow_le_pow_left₀ nonneg keep 2]

theorem exact_obstruction (p q b : ℝ) (d : p ≠ q)
    (cert : (b*(p-q))^2 ≤ 1-(1:ℝ)^2) : b=0 := by
  by_contra bad
  have h := sq_pos_of_ne_zero (mul_ne_zero bad (sub_ne_zero.mpr d))
  linarith

theorem symmetric (p q a : ℝ) (unit : p^2+q^2=1)
    (nn : 0 ≤ a) (test : a ≤ p*q+q*p) :
    a^2 ≤ 4*q^2*(1-q^2) := by
  have h : 4*q^2*(1-q^2)=(p*q+q*p)^2 := by
    rw [show 1-q^2=p^2 by linarith]
    ring
  rw [h]
  exact pow_le_pow_left₀ nn test 2

/-- Overlapping purified records can attain nonzero transfer even when
    the allowable leakage shrinks quadratically in that transfer. -/
theorem small_transfer (p q t : ℝ) (n : p+q=1)
    (c : p>0) (d : q>0) :
    p*(1-t*q/p)^2 + q*(1-t*p/q)^2 - (1-t)^2 =
      t^2 * ((p-q)^2/(p*q)) := by
  field_simp
  ring_nf
  nlinarith only [congrArg (fun x => p*q*x) n, congrArg (fun x => t*p*q*x) n,
    congrArg (fun x => t^2*(p^2-p*q+q^2)*x) n]


section Coordinates

variable {I J : Type} [Fintype I] [Fintype J]

def dot (u v : J → ℝ) : ℝ := ∑ j, u j * v j

/-- Real coordinates may include both quadratures of a complex vector. -/
theorem expand_residual (u v z : J → ℝ) (a b : ℝ) :
    (∑ j, (z j - a*u j - b*v j)^2) =
      dot z z + a^2*dot u u + b^2*dot v v -
      2*a*dot u z - 2*b*dot v z + 2*a*b*dot u v := by
  unfold dot
  simp_rw [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem bessel_pair (u v z : J → ℝ)
    (hu : dot u u=1) (hv : dot v v=1) (orth : dot u v=0) :
    (dot u z)^2+(dot v z)^2 ≤ dot z z := by
  have h : 0 ≤ ∑ j, (z j - dot u z*u j - dot v z*v j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [expand_residual, hu, hv, orth] at h
  linarith

/-- Full finite-real-coordinate bound. z is the tested purification,
    with sector norms fixed by the untouched report. -/
theorem local_bound (u v z : I → J → ℝ) (p q t : I → ℝ) (α β : ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ i, dot (v i) (v i) = 1)
    (orth : ∀ i, dot (u i) (v i) = 0)
    (untouched : ∀ i, dot (z i) (z i) = (p i)^2)
    (ht : ∀ i, 0 ≤ t i)
    (support : ∀ i, (t i)^2 = (p i)^2*((α*p i)^2+(β*q i)^2)) :
    α*(∑ i, p i*dot (u i) (z i)) + β*(∑ i, q i*dot (v i) (z i)) ≤ ∑ i, t i := by
  refine support_function p q _ _ t α β ?_ ht support
  intro i
  rw [← untouched]
  exact bessel_pair _ _ _ (hu i) (hv i) (orth i)

/-- An exact two-branch output on an untouched event of different
    probabilities forces the transferred amplitude to vanish. -/
theorem no_exact_switch (u v z : J → ℝ) (p q a b : ℝ)
    (hu : dot u u=1) (hv : dot v v=1) (orth : dot u v=0)
    (untouched : dot z z = p^2) (reports : p^2 ≠ q^2)
    (accepted : ∀ j, z j = a*p*u j + b*q*v j) (unit : a^2+b^2=1) : b=0 := by
  have norm : dot z z = (a*p)^2*dot u u + (b*q)^2*dot v v + 2*(a*p)*(b*q)*dot u v := by
    unfold dot
    simp_rw [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [accepted]; ring
  rw [hu,hv,orth,untouched] at norm
  have h : b^2 * (p^2-q^2) = 0 := by
    nlinarith only [norm, congrArg (fun x => x*p^2) unit]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr reports))


/-- In an eigenbasis of the positive square root, the polar-factor
    upper bound is an exact nonnegative sum of column distances. -/
theorem polar_loss (u w : I → J → ℝ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, dot (u i) (u i) = 1) (hw : ∀ i, dot (w i) (w i) = 1) :
    2*((∑ i, d i) - (∑ i, d i * dot (u i) (w i))) =
      (∑ i, d i * ∑ j, (u i j - w i j)^2) ∧
    (∑ i, d i * dot (u i) (w i)) ≤ ∑ i, d i := by
  have h : 2*((∑ i, d i) - (∑ i, d i * dot (u i) (w i))) =
      (∑ i, d i * ∑ j, (u i j - w i j)^2) := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    have g := expand_residual (w i) (u i) (u i) 1 0
    have rev : dot (w i) (u i) = dot (u i) (w i) :=
      sum_congr rfl fun j _ => mul_comm _ _
    simp only [zero_mul, one_mul,sub_zero,hu,hw,rev] at g
    rw [g]
    ring
  refine ⟨h,?_⟩
  have hpos : 0 ≤ ∑ i, d i * ∑ j, (u i j - w i j)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hd i) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- A supporting local unitary gives the best acceptance at that
    transferred population, even against channels using an environment. -/
theorem optimal (x y u v r h : ℝ) (valid : u + r*v ≤ h)
    (matched : x + r*y = h) (same : y = v) (nn : 0 ≤ u) :
    1 - x^2 - y^2 ≤ 1 - u^2 - v^2 := by
  rw [same] at matched ⊢
  have z : u ≤ x := by linarith
  linarith only [pow_le_pow_left₀ nn z 2]

/-- First-order cost if part of the alternative report support is absent
    from the source. h is the overlap of the target with a pure record. -/
theorem pure_record (x y h : ℝ) (hp : 0 < h) (boundary : x^2*h + y^2 = h) :
    1 - x^2 - y^2 = (1/h-1)*y^2 := by
  field_simp
  linarith

#print axioms polar_loss
#print axioms optimal
#print axioms pure_record


/-- D is the actual joint law minus the calibrated law for each
    resulting command and report. e = true singles out the old display.
    The report marginal retains an excess mass b*(p-w) on this event. -/
theorem display_variation (D : I → J → ℝ) (e : J → Bool)
    (p w b : ℝ) (norm : ∑ i, ∑ j, D i j = 0)
    (untouched : (∑ i, ∑ j, if e j then D i j else 0) =
      p - ((1-b)*p + b*w)) :
    b*(p-w) ≤ (∑ i, ∑ j, |D i j|)/2 := by
  have contrast : (2:ℝ)*(∑ i, ∑ j, if e j then D i j else 0) -
      (∑ i, ∑ j, D i j) ≤ ∑ i, ∑ j, |D i j| := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    by_cases h : e j = true
    · simp only [h, if_true]
      linarith only [le_abs_self (D i j)]
    · rw [if_neg h, mul_zero, zero_sub]
      exact neg_le_abs (D i j)
  rw [untouched,norm] at contrast
  linarith

theorem four_display (p w b : ℝ) (norm : p+3*w=1) :
    b*(p-w) = ((4*p-1)/3)*b := by
  rw [show w=(1-p)/3 by linarith]
  ring

#print axioms display_variation
#print axioms four_display

end Coordinates

#print axioms expand_residual
#print axioms bessel_pair
#print axioms local_bound
#print axioms no_exact_switch
#print axioms sector
#print axioms support_function
#print axioms saturate
#print axioms reflected
#print axioms binary_disk
#print axioms leakage
#print axioms exact_obstruction
#print axioms symmetric
#print axioms small_transfer
end RecordedChoice
