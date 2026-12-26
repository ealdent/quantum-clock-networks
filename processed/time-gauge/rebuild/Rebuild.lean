import Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Real-variable facts behind the attempt to rebuild the reading of the
   diamond from the entanglement of pairs of regions, with no shape
   given. The first part is about any arrangement of points on a line:
   the relations that its cross ratios obey, which are the relations a
   set of pairs must obey before it can be said to agree on a reading.
   The second part is the local form of the same demand: the kernel of a
   relabelled lowest state solves Liouville's equation, and the kernel of
   a state with quanta added to one mode does not. No field, state of a
   field or entropy is defined here. The step from a state to an apparent
   cross ratio is numerical and is in numerics.py. -/
noncomputable section
open Real

namespace Rebuild
open Field

/-! ### What every arrangement of points obeys -/

/-- **Two regions and the two gaps between them.** Their cross ratios
    add to one. -/
theorem complement (p q r t : ℝ) (h₁ : r - p ≠ 0) (h₂ : t - q ≠ 0) :
    cr p q r t + cr q r t p = 1 := by
  unfold cr
  have h₃ : p - r ≠ 0 := fun h => h₁ (by linarith)
  field_simp
  ring

/-- The order in which the two regions are named does not matter. -/
theorem swap (p q r t : ℝ) : cr p q r t = cr r t p q := by
  unfold cr
  congr 1 <;> ring

/-- What a cross ratio leaves of one. -/
theorem left_over (p q r t : ℝ) (h₁ : r - p ≠ 0) (h₂ : t - q ≠ 0) :
    1 - cr p q r t = (r - q) * (t - p) / ((r - p) * (t - q)) := by
  unfold cr
  field_simp
  ring

/-- **Gluing.** For a region (p, q) and two adjoining regions (r, t) and
    (t, u), what the cross ratio with the union leaves of one is the
    product of what the two parts leave. -/
theorem glue (p q r t u : ℝ) (h₁ : r - p ≠ 0) (h₂ : t - q ≠ 0) (h₃ : t - p ≠ 0)
    (h₄ : u - q ≠ 0) :
    1 - cr p q r u = (1 - cr p q r t) * (1 - cr p q t u) := by
  rw [left_over p q r u h₁ h₄, left_over p q r t h₁ h₂, left_over p q t u h₃ h₄]
  field_simp

/-- In logarithms the same quantity adds, as a measure on pairs of
    points would. -/
theorem glue_log (p q r t u : ℝ) (h₁ : r - p ≠ 0) (h₂ : t - q ≠ 0) (h₃ : t - p ≠ 0)
    (h₄ : u - q ≠ 0) (a : 0 < 1 - cr p q r t) (b : 0 < 1 - cr p q t u) :
    -log (1 - cr p q r u) = -log (1 - cr p q r t) + -log (1 - cr p q t u) := by
  rw [glue p q r t u h₁ h₂ h₃ h₄, log_mul a.ne' b.ne']
  ring

/-- **Three points and one cross ratio fix the fourth point.** So an
    arrangement of n points has n - 3 numbers in it once three points are
    placed, and every further pair of regions is a check. -/
theorem fourth_point (p q r t t' : ℝ) (hqp : q - p ≠ 0) (hrp : r - p ≠ 0) (hqr : q - r ≠ 0)
    (ht : t - q ≠ 0) (ht' : t' - q ≠ 0) (h : cr p q r t = cr p q r t') : t = t' := by
  unfold cr at h
  rw [div_eq_div_iff (mul_ne_zero hrp ht) (mul_ne_zero hrp ht')] at h
  have key : (q - p) * (r - p) * (q - r) * (t' - t) = 0 := by linear_combination h
  have hne : (q - p) * (r - p) * (q - r) ≠ 0 := mul_ne_zero (mul_ne_zero hqp hrp) hqr
  have e : t' - t = 0 := by
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' hne
    · exact h'
  linarith

/-! ### Three readings of one diamond -/

/-- Cross ratio of the two wedges, the gaps between the rays, in the
    coordinate t = tan (σ_S / 2). With `diamond_cr` it is cos² σ_S
    against sin² σ_S. -/
theorem wedges (t : ℝ) (ht : t ≠ 0) :
    cr t (1 / t) (-1 / t) (-t) = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
  have hp : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 1 / t - -t ≠ 0 := by
    have e : 1 / t - -t = (1 + t ^ 2) / t := by
      field_simp
      ring
    rw [e]
    exact div_ne_zero hp ht
  have h2 : -1 / t - t ≠ 0 := by
    have e : -1 / t - t = -((1 + t ^ 2) / t) := by
      field_simp
      ring
    rw [e]
    exact neg_ne_zero.mpr (div_ne_zero hp ht)
  have c := complement (-t) t (1 / t) (-1 / t) h1 h2
  rw [diamond_cr t ht] at c
  have e : cr t (1 / t) (-1 / t) (-t) = 1 - (2 * t / (1 + t ^ 2)) ^ 2 := by linarith
  rw [e]
  field_simp
  ring

/-- The reading from the two rays. -/
theorem ray_reading (s : ℝ) : 1 / 2 * log (odds (eta s)) = s := by
  rw [eta_odds, log_exp]
  ring

/-- The reading from the two wedges, whose cross ratio is 1 - η. -/
theorem wedge_reading (s : ℝ) : 1 / 2 * log ((1 - (1 - eta s)) / (1 - eta s)) = s := by
  have e : (1 - (1 - eta s)) / (1 - eta s) = odds (eta s) := by
    unfold odds
    ring
  rw [e]
  exact ray_reading s

/-- What the cross ratio of the piece (u₁, u₂) of the right ray and the
    piece (v₁, v₂) of the left ray leaves of one. -/
def far (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  (1 + u₁ * v₂) * (1 + u₂ * v₁) / ((1 + u₁ * v₁) * (1 + u₂ * v₂))

theorem piece_far (u₁ u₂ v₁ v₂ : ℝ) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (a : 1 + u₁ * v₁ ≠ 0)
    (b : 1 + u₂ * v₂ ≠ 0) :
    1 - cr (-1 / v₁) (-1 / v₂) u₁ u₂ = far u₁ u₂ v₁ v₂ := by
  rw [two_ray_cr u₁ u₂ v₁ v₂ h₁ h₂]
  unfold far
  field_simp
  ring

/-- Cutting the right ray. -/
theorem split_right (u₁ u₂ u₃ v₁ v₂ : ℝ) (a : 1 + u₁ * v₁ ≠ 0) (b : 1 + u₂ * v₂ ≠ 0)
    (c : 1 + u₂ * v₁ ≠ 0) (d : 1 + u₃ * v₂ ≠ 0) :
    far u₁ u₂ v₁ v₂ * far u₂ u₃ v₁ v₂ = far u₁ u₃ v₁ v₂ := by
  unfold far
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero a b) (mul_ne_zero c d))
    (mul_ne_zero a d)]
  ring

/-- Cutting the left ray. -/
theorem split_left (u₁ u₂ v₁ v₂ v₃ : ℝ) (a : 1 + u₁ * v₁ ≠ 0) (b : 1 + u₂ * v₂ ≠ 0)
    (c : 1 + u₁ * v₂ ≠ 0) (d : 1 + u₂ * v₃ ≠ 0) :
    far u₁ u₂ v₁ v₂ * far u₁ u₂ v₂ v₃ = far u₁ u₂ v₁ v₃ := by
  unfold far
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero a b) (mul_ne_zero c d))
    (mul_ne_zero a d)]
  ring

/-- **Four pieces.** Cut the right ray at the fraction q and the left ray
    at the fraction p. The four pairs of pieces between them leave 1 /
    (1 + b²), which is what the two whole rays leave, wherever the cuts
    are. Here b = e^s. -/
theorem four_pieces (b q p : ℝ) (hb : 0 < b) (hq : 0 < q) (hp : 0 < p) :
    far 0 (b * q) 0 (b * p) * far 0 (b * q) (b * p) b *
      (far (b * q) b 0 (b * p) * far (b * q) b (b * p) b) = 1 / (1 + b ^ 2) := by
  unfold far
  have h1 : (1 + b * q * (b * p) : ℝ) ≠ 0 := by positivity
  have h2 : (1 + b * q * b : ℝ) ≠ 0 := by positivity
  have h3 : (1 + b * (b * p) : ℝ) ≠ 0 := by positivity
  have h4 : (1 + b * b : ℝ) ≠ 0 := by positivity
  have h5 : (1 + b ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The reading from the four pairs of pieces, with no knowledge of
    where the cuts are. -/
theorem pieces_reading (s q p : ℝ) (hq : 0 < q) (hp : 0 < p) :
    1 / 2 * log (1 / (far 0 (exp s * q) 0 (exp s * p) * far 0 (exp s * q) (exp s * p) (exp s) *
      (far (exp s * q) (exp s) 0 (exp s * p) * far (exp s * q) (exp s) (exp s * p) (exp s)))
      - 1) = s := by
  rw [four_pieces (exp s) q p (exp_pos s) hq hp]
  have e : 1 / (1 / (1 + exp s ^ 2)) - 1 = exp (2 * s) := by
    rw [one_div_one_div, two_mul, exp_add]
    ring
  rw [e, log_exp]
  ring

/-! ### The same demand between neighbouring points -/

/-- The kernel of the lowest state after a change of label f, on a line:
    f'(x) f'(y) / (f(x) - f(y))². -/
def ker (f f' : ℝ → ℝ) (x y : ℝ) : ℝ := f' x * f' y / (f x - f y) ^ 2

/-- The slope of the logarithm of the kernel in its second point. -/
theorem liouville_first (f f' f'' : ℝ → ℝ) (x y : ℝ) (hf : HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' (f'' y) y) (hx : f' x ≠ 0) (hy : f' y ≠ 0) (hxy : f x - f y ≠ 0) :
    HasDerivAt (fun z => log (ker f f' x z)) (f'' y / f' y + 2 * f' y / (f x - f y)) y := by
  unfold ker
  have hnum : HasDerivAt (fun z => f' x * f' z) (f' x * f'' y) y := hf'.const_mul (f' x)
  have hsub : HasDerivAt (fun z => f x - f z) (-(f' y)) y := hf.const_sub (f x)
  have hden : HasDerivAt (fun z => (f x - f z) ^ 2)
      (((2 : ℕ) : ℝ) * (f x - f y) ^ (2 - 1) * -(f' y)) y := hsub.pow 2
  have hq := hnum.div hden (pow_ne_zero 2 hxy)
  have hk : f' x * f' y / (f x - f y) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hx hy) (pow_ne_zero 2 hxy)
  convert hq.log hk using 1
  norm_num
  field_simp

/-- **Liouville's equation.** The slope of that slope in the first point
    is minus twice the kernel: the mixed second derivative of log k is
    -2k, whatever the change of label. -/
theorem liouville (f f' f'' : ℝ → ℝ) (x y : ℝ) (hf : HasDerivAt f (f' x) x)
    (hxy : f x - f y ≠ 0) :
    HasDerivAt (fun z => f'' y / f' y + 2 * f' y / (f z - f y)) (-2 * ker f f' x y) x := by
  unfold ker
  have hsub : HasDerivAt (fun z => f z - f y) (f' x) x := hf.sub_const (f y)
  have hq := (hasDerivAt_const x (2 * f' y)).div hsub hxy
  have hs := hq.const_add (f'' y / f' y)
  convert hs using 1
  field_simp
  ring

/-- The kernel is e^{-12 S} for the entropy S = (1/12) log ((f(x) -
    f(y))² / (f'(x) f'(y))) of the interval between the two points, so
    Liouville's equation is an equation for that entropy. -/
theorem entropy_kernel (f f' : ℝ → ℝ) (x y : ℝ) (hx : 0 < f' x) (hy : 0 < f' y)
    (hxy : f x - f y ≠ 0) :
    exp (-12 * (1 / 12 * log ((f x - f y) ^ 2 / (f' x * f' y)))) = ker f f' x y := by
  have hsq : 0 < (f x - f y) ^ 2 := by positivity
  have hpos : 0 < (f x - f y) ^ 2 / (f' x * f' y) := by positivity
  have e : -12 * (1 / 12 * log ((f x - f y) ^ 2 / (f' x * f' y))) =
      -log ((f x - f y) ^ 2 / (f' x * f' y)) := by ring
  rw [e, exp_neg, exp_log hpos]
  unfold ker
  rw [inv_div]

/-! ### Kernels that depend on the separation only -/

/-- What Liouville's equation leaves over for a kernel g(x - y), from the
    value of g and of its first two derivatives at the separation: the
    mixed derivative of log g(x - y) is minus the second derivative of
    log g. -/
def defect (g g' g'' : ℝ) : ℝ := -((g'' * g - g' ^ 2) / g ^ 2) + 2 * g

/-- The second derivative of log g, which `defect` uses. -/
theorem log_second (g g' g'' : ℝ → ℝ) (t : ℝ) (h1 : HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' (g'' t) t) (h : g t ≠ 0) :
    HasDerivAt (fun z => g' z / g z) ((g'' t * g t - g' t ^ 2) / g t ^ 2) t := by
  convert h2.div h1 h using 1
  ring

/-- A function of x - y: the slope in y is minus the slope in the
    separation. -/
theorem separation_slope (h h' : ℝ → ℝ) (x y : ℝ) (hh : HasDerivAt h (h' (x - y)) (x - y)) :
    HasDerivAt (fun z => h (x - z)) (-h' (x - y)) y := by
  have hi : HasDerivAt (fun z : ℝ => x - z) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub x
  have hc := hh.comp y hi
  convert hc using 1
  ring

/-- **The uniform kernels that pass.** a² / sin² (a t) solves Liouville's
    equation for every a. Here S and C are the sine and cosine of a t.
    The lowest state of the circle is a = 1/2. -/
theorem uniform_family (a S C : ℝ) (hS : S ≠ 0) (h : S ^ 2 + C ^ 2 = 1) :
    defect (a ^ 2 / S ^ 2) (-2 * a ^ 3 * C / S ^ 3)
      (2 * a ^ 4 / S ^ 2 + 6 * a ^ 4 * C ^ 2 / S ^ 4) = 0 := by
  unfold defect
  field_simp
  ring_nf
  linear_combination (-2 * a ^ 2) * h

/-- The same on a line: a² / sinh² (a t), the kernel of a warm state of
    an infinite line, solves it too. Here S and C are the hyperbolic sine
    and cosine of a t. -/
theorem uniform_line (a S C : ℝ) (hS : S ≠ 0) (h : C ^ 2 - S ^ 2 = 1) :
    defect (a ^ 2 / S ^ 2) (-2 * a ^ 3 * C / S ^ 3)
      (-2 * a ^ 4 / S ^ 2 + 6 * a ^ 4 * C ^ 2 / S ^ 4) = 0 := by
  unfold defect
  field_simp
  ring_nf
  linear_combination (-2 * a ^ 2) * h

/-- A warm state of a line is the lowest state in the label e^{2 a x}:
    the kernel of that label is a² / sinh² (a (x - y)). Here E and F are
    e^{2 a x} and e^{2 a y}, and the hyperbolic sine is written out. -/
theorem warm_line (a E F : ℝ) (hE : 0 < E) (hF : 0 < F) (hEF : E - F ≠ 0) :
    (2 * a * E) * (2 * a * F) / (E - F) ^ 2 =
      a ^ 2 / ((sqrt (E / F) - sqrt (F / E)) / 2) ^ 2 := by
  have hs : sqrt (E / F) * sqrt (F / E) = 1 := by
    rw [← sqrt_mul (by positivity)]
    have e : E / F * (F / E) = 1 := by
      field_simp
    rw [e, sqrt_one]
  have h1 : sqrt (E / F) ^ 2 = E / F := sq_sqrt (by positivity)
  have h2 : sqrt (F / E) ^ 2 = F / E := sq_sqrt (by positivity)
  have e : ((sqrt (E / F) - sqrt (F / E)) / 2) ^ 2 = (E - F) ^ 2 / (4 * E * F) := by
    have x : ((sqrt (E / F) - sqrt (F / E)) / 2) ^ 2 =
        (sqrt (E / F) ^ 2 + sqrt (F / E) ^ 2 - 2 * (sqrt (E / F) * sqrt (F / E))) / 4 := by ring
    rw [x, h1, h2, hs]
    field_simp
    ring
  rw [e]
  have hne : (E - F) ^ 2 ≠ 0 := pow_ne_zero 2 hEF
  field_simp
  ring

/-- The kernel of the circle's lowest state in two forms. -/
theorem vacuum_kernel (t : ℝ) : 1 / (2 * (1 - cos t)) = 1 / (4 * sin (t / 2) ^ 2) := by
  have e : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have h1 : cos t = cos (2 * (t / 2)) := by
      congr 1
      ring
    have h2 := sin_sq_add_cos_sq (t / 2)
    rw [h1, cos_two_mul]
    linarith
  rw [e]
  congr 1
  ring

/-- Kernel of the state with N quanta added to the first mode of the
    circle, at separation t. -/
def warm (N t : ℝ) : ℝ := 1 / (2 * (1 - cos t)) - 2 * N * cos t

theorem warm_slope (N t : ℝ) (h : 1 - cos t ≠ 0) :
    HasDerivAt (fun z => warm N z) (-sin t / (2 * (1 - cos t) ^ 2) + 2 * N * sin t) t := by
  unfold warm
  have hc : HasDerivAt (fun z => 1 - cos z) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  have hd : HasDerivAt (fun z => 2 * (1 - cos z)) (2 * sin t) t := hc.const_mul 2
  have h2 : 2 * (1 - cos t) ≠ 0 := mul_ne_zero two_ne_zero h
  have hq := (hasDerivAt_const t (1 : ℝ)).div hd h2
  have hn : HasDerivAt (fun z => 2 * N * cos z) (2 * N * -sin t) t :=
    (hasDerivAt_cos t).const_mul (2 * N)
  convert hq.sub hn using 1
  field_simp
  ring

theorem warm_second (N t : ℝ) (h : 1 - cos t ≠ 0) :
    HasDerivAt (fun z => -sin z / (2 * (1 - cos z) ^ 2) + 2 * N * sin z)
      (-cos t / (2 * (1 - cos t) ^ 2) + sin t ^ 2 / (1 - cos t) ^ 3 + 2 * N * cos t) t := by
  have hc : HasDerivAt (fun z => 1 - cos z) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  have hd : HasDerivAt (fun z => 2 * (1 - cos z) ^ 2) (2 * (2 * (1 - cos t) * sin t)) t := by
    have hp := hc.pow 2
    convert hp.const_mul 2 using 1
    simp
  have h2 : 2 * (1 - cos t) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h)
  have hs : HasDerivAt (fun z => -sin z) (-cos t) t := (hasDerivAt_sin t).neg
  have hq := hs.div hd h2
  have hn : HasDerivAt (fun z => 2 * N * sin z) (2 * N * cos t) t :=
    (hasDerivAt_sin t).const_mul (2 * N)
  convert hq.add hn using 1
  field_simp
  ring

/-- At the opposite point of the circle the kernel is 1/4 + 2N, its
    slope is zero and its second derivative is 1/8 - 2N. -/
theorem warm_opposite (N : ℝ) :
    warm N π = 1 / 4 + 2 * N ∧
      -sin π / (2 * (1 - cos π) ^ 2) + 2 * N * sin π = 0 ∧
      -cos π / (2 * (1 - cos π) ^ 2) + sin π ^ 2 / (1 - cos π) ^ 3 + 2 * N * cos π =
        1 / 8 - 2 * N := by
  unfold warm
  rw [cos_pi, sin_pi]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
  · ring

/-- **Quanta in one mode leave something over.** At the opposite point
    Liouville's equation is missed by 16 N (1 + 2N) / (1 + 8N). -/
theorem warm_defect (N : ℝ) (h : 1 + 8 * N ≠ 0) :
    defect (1 / 4 + 2 * N) 0 (1 / 8 - 2 * N) = 16 * N * (1 + 2 * N) / (1 + 8 * N) := by
  unfold defect
  have e : (1 / 4 + 2 * N : ℝ) = (1 + 8 * N) / 4 := by ring
  rw [e]
  field_simp
  ring

/-- It is not zero for any number of quanta above none. -/
theorem warm_fails (N : ℝ) (hN : 0 < N) : defect (1 / 4 + 2 * N) 0 (1 / 8 - 2 * N) ≠ 0 := by
  rw [warm_defect N (by positivity)]
  positivity

/-- With none the equation holds there. -/
theorem lowest_passes : defect (1 / 4 + 2 * 0) 0 (1 / 8 - 2 * 0) = 0 := by
  rw [warm_defect 0 (by norm_num)]
  norm_num

#print axioms complement
#print axioms swap
#print axioms left_over
#print axioms glue
#print axioms glue_log
#print axioms fourth_point
#print axioms wedges
#print axioms ray_reading
#print axioms wedge_reading
#print axioms piece_far
#print axioms split_right
#print axioms split_left
#print axioms four_pieces
#print axioms pieces_reading
#print axioms liouville_first
#print axioms liouville
#print axioms entropy_kernel
#print axioms log_second
#print axioms separation_slope
#print axioms uniform_family
#print axioms uniform_line
#print axioms warm_line
#print axioms vacuum_kernel
#print axioms warm_slope
#print axioms warm_second
#print axioms warm_opposite
#print axioms warm_defect
#print axioms warm_fails
#print axioms lowest_passes
end Rebuild
