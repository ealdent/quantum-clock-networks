import GowdyArealFormADM

/-!
# Pointwise ADM canonical one-form on the polarized areal chart

The path parameter varies the scale and both fields at fixed (T,x).
The spatial metric and its canonical momentum are those of the scaled
four-metric, with the sign of the time orientation carried by ε.
-/
noncomputable section
namespace ADM.Gowdy.ArealForm
open Real Finset
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

def variation (l : ℝ → ℝ) (f g : ℝ → Field) (a : ℝ) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => deriv (fun b => spatial (l b) (f b) (g b) p i j) a

def pull (ε : ℝ) (l : ℝ → ℝ) (f g : ℝ → Field) (a : ℝ) (p : ℝ × ℝ) :=
  pair (momentum ε (l a) (f a) (g a) p) (variation l f g a p)

variable {l : ℝ → ℝ} {f g : ℝ → Field} {a dl df dg L : ℝ} {p : ℝ × ℝ}

theorem diagonal_deriv (hL : 0 < l a) (hl : HasDerivAt l dl a)
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a)
    (i : I) :
    HasDerivAt (fun b => spatial (l b) (f b) (g b) p i i)
      (q (l a) (f a) (g a) p i * (dl / l a + ![dg - df,-df,df] i)) a := by
  fin_cases i
  · change HasDerivAt (fun b => l b * exp (g b p - f b p))
      (l a * exp (g a p - f a p) * (dl / l a + (dg - df))) a
    convert hl.mul (hg.sub hf).exp using 1
    simp only [Pi.sub_apply]
    field_simp
  · change HasDerivAt (fun b => l b * (p.1^2 * exp (-f b p)))
      (l a * (p.1^2 * exp (-f a p)) * (dl / l a + -df)) a
    convert hl.mul (hf.neg.exp.const_mul (p.1^2)) using 1
    simp only [Pi.neg_apply]
    field_simp
  · change HasDerivAt (fun b => l b * exp (f b p))
      (l a * exp (f a p) * (dl / l a + df)) a
    convert hl.mul hf.exp using 1
    field_simp

theorem variation_deriv (hL : 0 < l a) (hl : HasDerivAt l dl a)
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a)
    (i j : I) :
    HasDerivAt (fun b => spatial (l b) (f b) (g b) p i j) (variation l f g a p i j) a := by
  by_cases h : i = j
  · subst j
    have hd := diagonal_deriv hL hl hf hg i
    rw [variation,hd.deriv]
    exact hd
  simp only [variation,spatial_eq,if_neg h,deriv_const]
  exact hasDerivAt_const _ _

theorem log_variation (hp : 0 < p.1) (hL : 0 < l a) (hl : HasDerivAt l dl a)
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a)
    (i : I) :
    variation l f g a p i i / q (l a) (f a) (g a) p i =
      dl / l a + ![dg - df,-df,df] i := by
  rw [variation,(diagonal_deriv hL hl hf hg i).deriv,
    mul_div_cancel_left₀ _ (q_pos hL (f a) (g a) hp i).ne']

theorem pull_sum (ε : ℝ) (l : ℝ → ℝ) (f g : ℝ → Field) (a : ℝ) (p : ℝ × ℝ) :
    pull ε l f g a p =
      ∑ i, mixed ε (l a) (f a) (g a) p i * variation l f g a p i i /
        q (l a) (f a) (g a) p i :=
  momentum_pair _ _ _ _ _ _

/-- Exact pointwise contraction for any path through a positive-scale slice. -/
theorem pullback (ε : ℝ) (hp : 0 < p.1) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a)) (hl : HasDerivAt l dl a)
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a) :
    pull ε l f g a p = ε * l a * (u (f a) p * df - dg) +
      ε * (u (f a) p - 2 - E (g a) p) * dl := by
  rw [pull_sum]
  simp only [mul_div_assoc,log_variation hp hL hl hf hg,
    mixed_eq ε hL hφ hγ hp,Fin.sum_univ_three]
  simp
  field_simp
  ring

/-- Adding the actual derivative of ε L γ exhibits the scalar pair and the
scale coefficient, including the homogeneous part of γ. -/
theorem pullback_exact (ε : ℝ) (hp : 0 < p.1) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a)) (hl : HasDerivAt l dl a)
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a) :
    pull ε l f g a p + ε * deriv (fun b => l b * g b p) a =
      ε * l a * u (f a) p * df + ε * (g a p + u (f a) p - 2 - E (g a) p) * dl := by
  have h : HasDerivAt (fun b => l b * g b p) (dl * g a p + l a * dg) a := hl.mul hg
  rw [pullback ε hp hL hφ hγ hl hf hg,h.deriv]
  ring

theorem fixed_scale (ε : ℝ) (hp : 0 < p.1) (hL : 0 < L)
    (hφ : Regular (f a)) (hγ : Regular (g a))
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a) :
    pull ε (fun _ => L) f g a p = ε * L * (u (f a) p * df - dg) := by
  simpa only [mul_zero,add_zero] using
    pullback ε hp hL hφ hγ (hasDerivAt_const a L) hf hg

theorem fixed_scale_exact (ε : ℝ) (hp : 0 < p.1) (hL : 0 < L)
    (hφ : Regular (f a)) (hγ : Regular (g a))
    (hf : HasDerivAt (fun b => f b p) df a) (hg : HasDerivAt (fun b => g b p) dg a) :
    pull ε (fun _ => L) f g a p + ε * L * deriv (fun b => g b p) a =
      ε * L * u (f a) p * df := by
  rw [fixed_scale ε hp hL hφ hγ hf hg,hg.deriv]
  ring

#print axioms variation
#print axioms pull
#print axioms diagonal_deriv
#print axioms variation_deriv
#print axioms log_variation
#print axioms pull_sum
#print axioms pullback
#print axioms pullback_exact
#print axioms fixed_scale
#print axioms fixed_scale_exact

end ADM.Gowdy.ArealForm
