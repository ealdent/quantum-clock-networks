import Frontiers.path_capacity.extensions.ClockShell

/-! A rank-one POVM density relative to the requested date law. The integral over all dates is the identity exactly when the output mean is stationary. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable (C : Clock d) (μ : Measure Interval)

def density (t : Interval) : CMat C.active :=
  Matrix.of fun a b => wave ((b.val-a.val)*t.val)

def screen (s : Set Interval) := weight μ (density C) s

theorem continuous : Continuous (density C) := by
  apply continuous_matrix
  intro i j
  simp only [density,Matrix.of_apply,wave]
  fun_prop

def pointer (t : Interval) (a : C.active) := star (wave (a.val*t.val))

theorem rank_one (t : Interval) :
    density C t = vecMulVec (pointer C t) (star (pointer C t)) := by
  ext i j
  simp only [density,Matrix.of_apply,pointer,vecMulVec_apply,Pi.star_apply,star_star,
    wave_difference,sub_mul]

theorem positive [IsProbabilityMeasure μ] (s) : (screen C μ s).PosSemidef := by
  apply integral_ps μ _ s (continuous C)
  intro t
  rw [rank_one]
  exact posSemidef_vecMulVec_self_star _

theorem resolve (s : Set Interval) :
    read (pair C) (screen C μ s) = event C μ s := by
  ext i j
  rw [event,weight,Matrix.of_apply]
  simp only [C.cell,integral_const_mul]
  rcases (C.pos i).eq_or_lt with a|a
  · simp [read,pair_entry,Clock.columns,← a]
  rcases (C.pos j).eq_or_lt with b|b
  · simp [read,pair_entry,Clock.columns,← b]
  exact formula C i j _ a b

theorem complete [IsProbabilityMeasure μ] (h : C.quiet (C.source.average μ)) :
    screen C μ Set.univ = 1 := by
  ext a b
  rw [screen,weight,Matrix.of_apply,Measure.restrict_univ,Matrix.one_apply]
  by_cases e : a = b
  · subst b
    simp [density,wave]
  rw [if_neg e]
  exact C.phase_cancel μ h b.property a.property (fun t => e (Subtype.ext t.symm))

def detector [IsProbabilityMeasure μ] (h : C.quiet (C.source.average μ)) : Reader C.active where
  E := screen C μ
  pos s _ := positive C μ s
  all := complete C μ h
  sigma := additive μ _ (continuous C)

end
end RemoteTime
