import ModularTime.AreaReadCircle

/-! Functions for which the supporting trigonometric polynomial is a global
minorant. Both the first and second moment costs meet these hypotheses. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

abbrev arc := Ioo (0:ℝ) (2*π)

structure Cost where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  zero : f 0 = 0
  inc : StrictMonoOn f (Ici 0)
  first : ∀ t, HasDerivAt f (g t) t
  second : ∀ t, HasDerivAt g (h t) t
  pos : ∀ t ∈ arc, 0 < f t - g t*sin t + h t*(1-cos t)

theorem gap_pos {t : ℝ} (ht : t ∈ arc) : 0 < 1-cos t := by
  apply sub_pos.mpr
  apply lt_of_le_of_ne (cos_le_one t)
  exact mt (cos_eq_one_iff_of_lt_of_lt (by linarith only [pi_pos,ht.1]) ht.2).mp ht.1.ne'

def linear : Cost where
  f := id
  g := fun _ => 1
  h := fun _ => 0
  zero := rfl
  inc := fun _ _ _ _ h => h
  first := hasDerivAt_id
  second := fun t => hasDerivAt_const _ _
  pos := fun t ht => by simpa [sub_pos] using sin_lt ht.1

def quadratic : Cost where
  f := fun t => t^2
  g := fun t => 2*t
  h := fun _ => 2
  zero := by norm_num
  inc := fun _ hs _ _ h => pow_lt_pow_left₀ h hs (by decide)
  first := fun t => by simpa using hasDerivAt_pow 2 t
  second := fun t => by simpa using (hasDerivAt_id' t).const_mul 2
  pos := fun t ht => by
    linarith only [sq_nonneg (t-sin t),sq_pos_of_pos (gap_pos ht),sin_sq_add_cos_sq t]

def slope (c : Cost) (t : ℝ) := c.f t*sin t/(1-cos t)-c.g t
def ratio (c : Cost) (d t : ℝ) := (c.f t-slope c d*sin t)/(1-cos t)

def support (c : Cost) (d t : ℝ) :=
  ratio c d d*(1-cos t) + slope c d*sin t

end ModularTime.Gowdy.HistoryReader.DiskChord
