import GowdyArealForm

/-!
# The pointwise ADM form along a moving areal slice

The parameter varies the scale, the evaluation time, and the fields.
Both scalar variations are total derivatives evaluated at the moving
point. The spatial coordinate x remains fixed.
-/
noncomputable section
namespace ADM.Gowdy.ArealAction
open Real
open ArealForm (spatial momentum mixed q u E)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def variation (l T : ℝ → ℝ) (f g : ℝ → Field) (a x : ℝ) : Tensor ℝ :=
  fun i j => deriv (fun b => spatial (l b) (f b) (g b) (T b,x) i j) a

def pull (ε : ℝ) (l T : ℝ → ℝ) (f g : ℝ → Field) (a x : ℝ) :=
  pair (momentum ε (l a) (f a) (g a) (T a,x)) (variation l T f g a x)

variable {l T : ℝ → ℝ} {f g : ℝ → Field} {a x dl dT df dg : ℝ}

theorem diagonal_deriv (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) (i : I) :
    HasDerivAt (fun b => spatial (l b) (f b) (g b) (T b,x) i i)
      (q (l a) (f a) (g a) (T a,x) i *
        (dl / l a + ![dg - df,2 * dT / T a - df,df] i)) a := by
  fin_cases i
  · change HasDerivAt (fun b => l b * exp (g b (T b,x) - f b (T b,x)))
      (l a * exp (g a (T a,x) - f a (T a,x)) * (dl / l a + (dg - df))) a
    convert hl.mul (hg.sub hf).exp using 1
    simp only [Pi.sub_apply]
    field_simp
  · change HasDerivAt (fun b => l b * (T b ^ 2 * exp (-f b (T b,x))))
      (l a * (T a ^ 2 * exp (-f a (T a,x))) * (dl / l a + (2*dT / T a - df))) a
    convert hl.mul ((hT.pow 2).mul hf.neg.exp) using 1
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring
  · change HasDerivAt (fun b => l b * exp (f b (T b,x)))
      (l a * exp (f a (T a,x)) * (dl / l a + df)) a
    convert hl.mul hf.exp using 1
    field_simp

theorem variation_deriv (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) (i j : I) :
    HasDerivAt (fun b => spatial (l b) (f b) (g b) (T b,x) i j)
      (variation l T f g a x i j) a := by
  by_cases h : i = j
  · subst j
    have hd := diagonal_deriv ht hL hl hT hf hg i
    rw [variation,hd.deriv]
    exact hd
  simp only [variation,ArealForm.spatial_eq,if_neg h,deriv_const]
  exact hasDerivAt_const _ _

theorem log_variation (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) (i : I) :
    variation l T f g a x i i / q (l a) (f a) (g a) (T a,x) i =
      dl / l a + ![dg - df,2 * dT / T a - df,df] i := by
  rw [variation,(diagonal_deriv ht hL hl hT hf hg i).deriv,
    mul_div_cancel_left₀ _ (ArealForm.q_pos (p := (T a,x)) hL (f a) (g a) ht i).ne']

/-- The extra term arises from the explicit T² in the y coordinate. -/
theorem pullback (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f g a x =
      ε * l a * (u (f a) (T a,x) * df - dg) +
      ε * (u (f a) (T a,x) - 2 - E (g a) (T a,x)) * dl -
      ε * l a * dt (g a) (T a,x) * dT := by
  rw [pull,ArealForm.momentum_pair]
  simp only [mul_div_assoc,log_variation ht hL hl hT hf hg,
    ArealForm.mixed_eq (p := (T a,x)) ε hL hφ hγ ht,Fin.sum_univ_three]
  simp [E]
  field_simp
  ring

/-- The exact correction uses the moving value of L γ. -/
theorem pullback_exact (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f g a x + ε * deriv (fun b => l b * g b (T b,x)) a =
      ε * l a * u (f a) (T a,x) * df +
      ε * (g a (T a,x) + u (f a) (T a,x) - 2 - E (g a) (T a,x)) * dl -
      ε * l a * dt (g a) (T a,x) * dT := by
  have h : HasDerivAt (fun b => l b * g b (T b,x)) (dl * g a (T a,x) + l a * dg) a :=
    hl.mul hg
  rw [pullback ε ht hL hφ hγ hl hT hf hg,h.deriv]
  ring

#print axioms variation
#print axioms pull
#print axioms diagonal_deriv
#print axioms variation_deriv
#print axioms log_variation
#print axioms pullback
#print axioms pullback_exact

end ADM.Gowdy.ArealAction
