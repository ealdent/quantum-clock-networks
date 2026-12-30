import ModularTime.GowCharacteristic

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def fringe (P : ℝ) := (1+Real.exp (-P/4))/2

namespace Input
variable {w : Probe E} (x : Input w)

def response := (1+(x.χ 1).re)/2

theorem probability_bound {r : ℝ} (p : 0 < r) (b : ℝ) :
    (x.response-fringe r⁻¹)^2 ≤ x.noise r b/(8*r) := by
  have h := x.characteristic p b
  have k := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (x.χ 1-(Real.exp (-1/(4*r)):ℂ))) 2
  rw [Complex.sub_re,Complex.ofReal_re,sq_abs] at k
  unfold response fringe
  rw [show -r⁻¹/4= -1/(4*r) by ring]
  have a := k.trans h
  field_simp at a ⊢
  linarith only [a]

end Input

def responseGain (P Q : ℝ) := -Real.exp (-Q/4)*dslope Real.exp 0 (-P/4- -Q/4)/8

theorem responseGain_mul (P Q : ℝ) :
    responseGain P Q*(P-Q)=fringe P-fringe Q := by
  have w := sub_smul_dslope Real.exp 0 (-P/4- -Q/4)
  rw [sub_zero,smul_eq_mul,Real.exp_zero] at w
  have j : Real.exp (-Q/4)*Real.exp (-P/4- -Q/4)=Real.exp (-P/4) := by
    rw [← Real.exp_add,show -Q/4+(-P/4- -Q/4)= -P/4 by ring]
  unfold responseGain fringe
  linear_combination Real.exp (-Q/4) / 2 * w + j/2

theorem responseGain_limit {v : ℝ} {f g : ℕ → ℝ} (i : Tendsto f atTop (𝓝 v))
    (j : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n => responseGain (f n) (g n)) atTop (𝓝 (-Real.exp (-v/4)/8)) := by
  have b := i.neg.div_const 4
  have c := j.neg.div_const 4
  have y := b.sub c
  rw [sub_self] at y
  have w : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.mpr Real.differentiableAt_exp
  have u := (c.rexp.neg.mul (w.tendsto.comp y)).div_const 8
  simpa only [responseGain,dslope_same,Real.deriv_exp,Real.exp_zero,mul_one] using u

theorem fringe_limit (p : 0 < s) (r : 0 < t) :
    Tendsto (fun n => (fringe (base s n)-fringe (base t n))/(tick n)^2)
      atTop (𝓝 (-Real.exp (-1/4)/8*contrast s t)) := by
  refine ((responseGain_limit (base_limit s) (base_limit t)).mul
    (base_scaled p r)).congr (fun n => ?_)
  rw [← mul_div_assoc,responseGain_mul]

theorem fringe_unique {F : ℕ → ℝ} (p : 0 < s) (r : 0 < t)
    (a : close F (fringe ∘ base s)) (b : close F (fringe ∘ base t)) : s=t :=
  zero_contrast p r ((mul_eq_zero.mp
    ((a.flip.trans b).coefficient (fringe_limit p r))).resolve_left
      (div_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (by norm_num)))
end ModularTime.Gowdy

