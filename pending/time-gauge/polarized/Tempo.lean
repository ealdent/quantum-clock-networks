import Surds

/- **The rate of clocks with both polarizations.** The rate of clocks at rest away from the axis is `e^{(H + γ) / 2}`. Here `γ` is written down in closed form, and it obeys the two equations that general relativity asks for. -/
namespace Tempo
open Whirl Twisted Curvature Crosswise Surds
open Filter Topology

/-- **The function `γ`.** -/
noncomputable def tempo (α ν ρ τ : ℝ) : ℝ :=
  let u := wide α ρ τ
  let v := wide (α + 2 * ν) ρ τ
  Real.log (u * (v - ρ ^ 2) * (u * v - ρ ^ 2 * τ ^ 2) ^ 2 / (v * (u - ρ ^ 2) * ((u ^ 2 - ρ ^ 2 * τ ^ 2) * (v ^ 2 - ρ ^ 2 * τ ^ 2)))) / 4

/-- The relative rates of change of the three numbers of the metric. -/
noncomputable def midT (u v r t : ℝ) : ℝ := t * (v - u) * (r ^ 2 * (u + v) - u * v - r ^ 2 * t ^ 2) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def midR (u v r t : ℝ) : ℝ := r * (v - u) * (t ^ 2 * (u + v) - u * v - r ^ 2 * t ^ 2) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def leanT (u v r t : ℝ) : ℝ := t * (r ^ 2 * (2 * u * v + v ^ 2 + r ^ 2 * t ^ 2) - (u + v) * (u * v + r ^ 2 * t ^ 2)) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def leanR (u v r t : ℝ) : ℝ := r * (t ^ 2 * (u + v) ^ 2 - (u + 2 * v) * (r ^ 2 * t ^ 2) - u * v ^ 2) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def skewT (u v r t : ℝ) : ℝ := t * (r ^ 2 * (u ^ 2 + 2 * v ^ 2 + 2 * u * v) - (u + v) * (r ^ 2 * t ^ 2 + u * v) - r ^ 4 * t ^ 2) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def skewR (u v r t : ℝ) : ℝ := r * (t ^ 2 * (u + v) ^ 2 - v * (r ^ 2 * t ^ 2) - u * v * (u + 2 * v)) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2))
noncomputable def tempoT (u v r t : ℝ) : ℝ := t * ((r ^ 2 * (u ^ 2 - r ^ 2 * t ^ 2) + (u * v * (u + v) - r ^ 2 * (u ^ 2 + v ^ 2 + u * v - r ^ 2 * t ^ 2))) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) - u ^ 2 * (u - r ^ 2) / (u ^ 2 - r ^ 2 * t ^ 2) ^ 2 - v ^ 2 * (v - r ^ 2) / (v ^ 2 - r ^ 2 * t ^ 2) ^ 2)

noncomputable def tempoR (u v r t : ℝ) : ℝ := r * (((u + t ^ 2) / (u ^ 2 - r ^ 2 * t ^ 2) - (v - t ^ 2) / (v ^ 2 - r ^ 2 * t ^ 2)) / 2 + (u * v * (u + v) - t ^ 2 * (u ^ 2 + v ^ 2 + u * v - r ^ 2 * t ^ 2)) / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) - u ^ 2 * (u - t ^ 2) / (u ^ 2 - r ^ 2 * t ^ 2) ^ 2 - v ^ 2 * (v - t ^ 2) / (v ^ 2 - r ^ 2 * t ^ 2) ^ 2)

theorem root_rate {N : ℝ → ℝ} {N' l s : ℝ} (h : HasDerivAt N N' s) (pos : 0 < N s) (e : N' = 2 * N s * l) : HasDerivAt (fun s => √(N s)) (√(N s) * l) s := by
  refine (h.sqrt pos.ne').congr_deriv ?_
  have p := Real.sqrt_pos.mpr pos
  rw [e, div_eq_iff (by positivity)]
  linear_combination (-2 * l) * Real.sq_sqrt pos.le

theorem time_combine {P Q O u v t r g x y xt xr zt zr ct cr : ℝ} (p : P ≠ 0) (q : Q ≠ 0) (o : O ≠ 0) (u0 : u ≠ 0)
    (key : t * g * (u * O) = r * (x * u * (xt * xr) + y * ((P * Q + t * zt) * (t * zr)) - v * O * (ct * cr))) :
    t * g / (P * Q) ^ 2 = r * (x / O * (xt / (P * Q) * (xr / (P * Q))) + y / (u * O) * ((1 + t * (zt / (P * Q))) * (t * (zr / (P * Q)))) - v / u * (ct / (P * Q) * (cr / (P * Q)))) := by
  have e : r * (x / O * (xt / (P * Q) * (xr / (P * Q))) + y / (u * O) * ((1 + t * (zt / (P * Q))) * (t * (zr / (P * Q)))) - v / u * (ct / (P * Q) * (cr / (P * Q)))) = r * (x * u * (xt * xr) + y * ((P * Q + t * zt) * (t * zr)) - v * O * (ct * cr)) / ((u * O) * (P * Q) ^ 2) := by
    field_simp
  rw [e, ← key]
  field_simp

theorem space_combine {P Q O u v t r g x y xt xr zt zr ct cr : ℝ} (p : P ≠ 0) (q : Q ≠ 0) (o : O ≠ 0) (u0 : u ≠ 0)
    (key : 2 * (r * g) * (u * O) = r * (x * u * (xt ^ 2 + xr ^ 2) + y * ((P * Q + t * zt) ^ 2 + (t * zr) ^ 2) - v * O * (ct ^ 2 + cr ^ 2))) :
    r * g / (P * Q) ^ 2 = r / 2 * (x / O * ((xt / (P * Q)) ^ 2 + (xr / (P * Q)) ^ 2) + y / (u * O) * ((1 + t * (zt / (P * Q))) ^ 2 + (t * (zr / (P * Q))) ^ 2) - v / u * ((ct / (P * Q)) ^ 2 + (cr / (P * Q)) ^ 2)) := by
  have e : r / 2 * (x / O * ((xt / (P * Q)) ^ 2 + (xr / (P * Q)) ^ 2) + y / (u * O) * ((1 + t * (zt / (P * Q))) ^ 2 + (t * (zr / (P * Q))) ^ 2) - v / u * ((ct / (P * Q)) ^ 2 + (cr / (P * Q)) ^ 2)) = r * (x * u * (xt ^ 2 + xr ^ 2) + y * ((P * Q + t * zt) ^ 2 + (t * zr) ^ 2) - v * O * (ct ^ 2 + cr ^ 2)) / (2 * (u * O) * (P * Q) ^ 2) := by
    field_simp
  rw [e, ← key]
  field_simp

section rates
variable {u v r t : ℝ} (u0 : u ≠ 0) (P : u ^ 2 - r ^ 2 * t ^ 2 ≠ 0) (Q : v ^ 2 - r ^ 2 * t ^ 2 ≠ 0) (O : u * v - r ^ 2 * t ^ 2 ≠ 0)

/-- The numerators of the two rates of `γ`. -/
noncomputable def topT (u v r t : ℝ) : ℝ := (r ^ 2 * (u ^ 2 - r ^ 2 * t ^ 2) + (u * v * (u + v) - r ^ 2 * (u ^ 2 + v ^ 2 + u * v - r ^ 2 * t ^ 2))) * ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) - u ^ 2 * (u - r ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2) ^ 2 - v ^ 2 * (v - r ^ 2) * (u ^ 2 - r ^ 2 * t ^ 2) ^ 2

noncomputable def topR (u v r t : ℝ) : ℝ := (((u + t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2) - (v - t ^ 2) * (u ^ 2 - r ^ 2 * t ^ 2)) + 2 * (u * v * (u + v) - t ^ 2 * (u ^ 2 + v ^ 2 + u * v - r ^ 2 * t ^ 2))) * ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) / 2 - u ^ 2 * (u - t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2) ^ 2 - v ^ 2 * (v - t ^ 2) * (u ^ 2 - r ^ 2 * t ^ 2) ^ 2

include P Q in
theorem tempoR_top : tempoR u v r t = r * topR u v r t / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) ^ 2 := by
  rw [tempoR, topR]
  generalize u ^ 2 - r ^ 2 * t ^ 2 = p at *
  generalize v ^ 2 - r ^ 2 * t ^ 2 = q at *
  field_simp

include P Q in
theorem tempoT_top : tempoT u v r t = t * topT u v r t / ((u ^ 2 - r ^ 2 * t ^ 2) * (v ^ 2 - r ^ 2 * t ^ 2)) ^ 2 := by
  rw [tempoT, topT]
  generalize u ^ 2 - r ^ 2 * t ^ 2 = p at *
  generalize v ^ 2 - r ^ 2 * t ^ 2 = q at *
  field_simp

include u0 P Q O in
/-- **The two equations for `γ`, as statements about numbers.** -/
theorem time_equation : tempoT u v r t = r * ((v - u) * (v - t ^ 2) / (u * v - r ^ 2 * t ^ 2) * (leanT u v r t * leanR u v r t) + (v - u) * (u - r ^ 2) / (u * (u * v - r ^ 2 * t ^ 2)) * ((1 + t * skewT u v r t) * (t * skewR u v r t)) - v / u * (midT u v r t * midR u v r t)) := by
  rw [tempoT_top P Q]
  refine time_combine P Q O u0 ?_
  rw [topT]
  ring
include u0 P Q O in
theorem space_equation : tempoR u v r t = r / 2 * ((v - u) * (v - t ^ 2) / (u * v - r ^ 2 * t ^ 2) * (leanT u v r t ^ 2 + leanR u v r t ^ 2) + (v - u) * (u - r ^ 2) / (u * (u * v - r ^ 2 * t ^ 2)) * ((1 + t * skewT u v r t) ^ 2 + (t * skewR u v r t) ^ 2) - v / u * (midT u v r t ^ 2 + midR u v r t ^ 2)) := by
  rw [tempoR_top P Q]
  refine space_combine P Q O u0 ?_
  rw [topR]
  ring
end rates

section functions
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)
include α0 ν0

/-- All numbers that appear below are positive. -/
theorem all_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < wide α r t ∧ 0 < wide (α + 2 * ν) r t ∧ 0 < wide α r t ^ 2 - r ^ 2 * t ^ 2 ∧ 0 < wide (α + 2 * ν) r t ^ 2 - r ^ 2 * t ^ 2 ∧ 0 < wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2
    ∧ 0 < wide α r t - r ^ 2 ∧ 0 < wide (α + 2 * ν) r t - r ^ 2 ∧ 0 < wide α r t - t ^ 2 ∧ 0 < wide (α + 2 * ν) r t - t ^ 2 ∧ 0 < wide (α + 2 * ν) r t - wide α r t := by
  have β0 : 0 < α + 2 * ν := by positivity
  exact ⟨wide_pos α0 hr t, wide_pos β0 hr t, wide_over α0 hr t, wide_over β0 hr t, cross_pos α0 ν0 hr t, sub_pos.mpr (wide_far α0 hr t), sub_pos.mpr (wide_far β0 hr t), sub_pos.mpr (wide_late α0 hr t), sub_pos.mpr (wide_late β0 hr t), sub_pos.mpr (wide_grows α0 ν0 t r)⟩

theorem mid_two : Two (fun t r => mid α ν r t) (fun t r => mid α ν r t * midT (wide α r t) (wide (α + 2 * ν) r t) r t) (fun t r => mid α ν r t * midR (wide α r t) (wide (α + 2 * ν) r t) r t) := fun t r hr => by
  obtain ⟨u0, v0, P, Q, O, -, -, -, -, -⟩ := all_pos α0 ν0 hr t
  obtain ⟨a, b⟩ := wide_two α0 t r hr
  obtain ⟨c, d⟩ := wide_two (A := α + 2 * ν) (by positivity) t r hr
  constructor
  · refine root_rate (N := fun t => wide (α + 2 * ν) r t / wide α r t) (c.fun_div a u0.ne') (div_pos v0 u0) ?_
    simp only [midT]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    field_simp
    rw [← hp, ← hq]
    ring
  · refine root_rate (N := fun r => wide (α + 2 * ν) r t / wide α r t) (d.fun_div b u0.ne') (div_pos v0 u0) ?_
    simp only [midR]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    field_simp
    rw [← hp, ← hq]
    ring

theorem lean_two : Two (fun t r => lean α ν r t) (fun t r => lean α ν r t * leanT (wide α r t) (wide (α + 2 * ν) r t) r t) (fun t r => lean α ν r t * leanR (wide α r t) (wide (α + 2 * ν) r t) r t) := fun t r hr => by
  obtain ⟨u0, v0, P, Q, O, -, -, -, e, g⟩ := all_pos α0 ν0 hr t
  obtain ⟨a, b⟩ := wide_two α0 t r hr
  obtain ⟨c, d⟩ := wide_two (A := α + 2 * ν) (by positivity) t r hr
  constructor
  · refine root_rate (N := fun t => (wide (α + 2 * ν) r t - wide α r t) * (wide (α + 2 * ν) r t - t ^ 2) / (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2)) (((c.fun_sub a).fun_mul (c.fun_sub (hasDerivAt_pow 2 t))).fun_div ((a.fun_mul c).fun_sub ((hasDerivAt_pow 2 t).const_mul (r ^ 2))) O.ne') (div_pos (mul_pos g e) O) ?_
    simp only [leanT]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    field_simp
    rw [← hp, ← hq, ← ho]
    ring
  · refine root_rate (N := fun r => (wide (α + 2 * ν) r t - wide α r t) * (wide (α + 2 * ν) r t - t ^ 2) / (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2)) (((d.fun_sub b).fun_mul (d.sub_const (t ^ 2))).fun_div ((b.fun_mul d).fun_sub ((hasDerivAt_pow 2 r).mul_const (t ^ 2))) O.ne') (div_pos (mul_pos g e) O) ?_
    simp only [leanR]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    field_simp
    rw [← hp, ← hq, ← ho]
    ring

theorem skew_two : Two (fun t r => skew α ν r t) (fun t r => skew α ν r t * skewT (wide α r t) (wide (α + 2 * ν) r t) r t) (fun t r => skew α ν r t * skewR (wide α r t) (wide (α + 2 * ν) r t) r t) := fun t r hr => by
  obtain ⟨u0, v0, P, Q, O, f, -, -, -, g⟩ := all_pos α0 ν0 hr t
  obtain ⟨a, b⟩ := wide_two α0 t r hr
  obtain ⟨c, d⟩ := wide_two (A := α + 2 * ν) (by positivity) t r hr
  constructor
  · refine root_rate (N := fun t => (wide (α + 2 * ν) r t - wide α r t) * (wide α r t - r ^ 2) / (wide α r t * (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2))) (((c.fun_sub a).fun_mul (a.sub_const (r ^ 2))).fun_div (a.fun_mul ((a.fun_mul c).fun_sub ((hasDerivAt_pow 2 t).const_mul (r ^ 2)))) (mul_pos u0 O).ne') (div_pos (mul_pos g f) (mul_pos u0 O)) ?_
    simp only [skewT]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    field_simp
    rw [← hp, ← hq, ← ho]
    ring
  · refine root_rate (N := fun r => (wide (α + 2 * ν) r t - wide α r t) * (wide α r t - r ^ 2) / (wide α r t * (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2))) (((d.fun_sub b).fun_mul (b.fun_sub (hasDerivAt_pow 2 r))).fun_div (b.fun_mul ((b.fun_mul d).fun_sub ((hasDerivAt_pow 2 r).mul_const (t ^ 2)))) (mul_pos u0 O).ne') (div_pos (mul_pos g f) (mul_pos u0 O)) ?_
    simp only [skewR]
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    clear a b c d
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    field_simp
    rw [← hp, ← hq, ← ho]
    ring

theorem tempo_logs {r : ℝ} (hr : 0 < r) (t : ℝ) : tempo α ν r t = (Real.log (wide α r t) + Real.log (wide (α + 2 * ν) r t - r ^ 2) + 2 * Real.log (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2) - (Real.log (wide (α + 2 * ν) r t) + Real.log (wide α r t - r ^ 2) + (Real.log (wide α r t ^ 2 - r ^ 2 * t ^ 2) + Real.log (wide (α + 2 * ν) r t ^ 2 - r ^ 2 * t ^ 2)))) / 4 := by
  obtain ⟨u0, v0, P, Q, O, f, g, -, -, -⟩ := all_pos α0 ν0 hr t
  rw [tempo]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul u0.ne' g.ne', Real.log_mul (by positivity) (by positivity), Real.log_mul v0.ne' f.ne', Real.log_mul P.ne' Q.ne', Real.log_pow]
  push_cast
  ring

theorem tempo_two : Two (fun t r => tempo α ν r t) (fun t r => tempoT (wide α r t) (wide (α + 2 * ν) r t) r t) (fun t r => tempoR (wide α r t) (wide (α + 2 * ν) r t) r t) := fun t r hr => by
  obtain ⟨u0, v0, P, Q, O, f, g, -, -, -⟩ := all_pos α0 ν0 hr t
  obtain ⟨a, b⟩ := wide_two α0 t r hr
  obtain ⟨c, d⟩ := wide_two (A := α + 2 * ν) (by positivity) t r hr
  constructor
  · have R := (hasDerivAt_pow 2 t).const_mul (r ^ 2)
    have h := ((((a.log u0.ne').fun_add ((c.sub_const (r ^ 2)).log g.ne')).fun_add ((((a.fun_mul c).fun_sub R).log O.ne').const_mul 2)).fun_sub
      (((c.log v0.ne').fun_add ((a.sub_const (r ^ 2)).log f.ne')).fun_add ((((a.fun_pow 2).fun_sub R).log P.ne').fun_add (((c.fun_pow 2).fun_sub R).log Q.ne')))).div_const 4
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => tempo_logs α0 ν0 hr s)).congr_deriv ?_
    simp only [tempoT]
    clear h a b c d R
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    generalize hf : u - r ^ 2 = m at *
    generalize hg : v - r ^ 2 = n at *
    field_simp
    rw [← hp, ← hq, ← ho, ← hf, ← hg]
    ring
  · have R := (hasDerivAt_pow 2 r).mul_const (t ^ 2)
    have S := hasDerivAt_pow 2 r
    have h := ((((b.log u0.ne').fun_add ((d.fun_sub S).log g.ne')).fun_add ((((b.fun_mul d).fun_sub R).log O.ne').const_mul 2)).fun_sub
      (((d.log v0.ne').fun_add ((b.fun_sub S).log f.ne')).fun_add ((((b.fun_pow 2).fun_sub R).log P.ne').fun_add (((d.fun_pow 2).fun_sub R).log Q.ne')))).div_const 4
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hr] with s hs using tempo_logs α0 ν0 hs t
    simp only [tempoR]
    clear h a b c d R S
    generalize wide α r t = u at *
    generalize wide (α + 2 * ν) r t = v at *
    push_cast
    generalize hp : u ^ 2 - r ^ 2 * t ^ 2 = p at *
    generalize hq : v ^ 2 - r ^ 2 * t ^ 2 = q at *
    generalize ho : u * v - r ^ 2 * t ^ 2 = o at *
    generalize hf : u - r ^ 2 = m at *
    generalize hg : v - r ^ 2 = n at *
    field_simp
    rw [← hp, ← hq, ← ho, ← hf, ← hg]
    ring
end functions

#print axioms root_rate
#print axioms time_combine
#print axioms space_combine
#print axioms tempoR_top
#print axioms tempoT_top
#print axioms time_equation
#print axioms space_equation
#print axioms all_pos
#print axioms mid_two
#print axioms lean_two
#print axioms skew_two
#print axioms tempo_logs
#print axioms tempo_two
end Tempo
