import Mathlib.Analysis.Analytic.Uniqueness
import ModularTime.AreaLawPrice
import ModularTime.AreaBandSupport

/-! A nonzero finite angular wave cannot vanish throughout an interval.
Apply real analyticity to the complex expansion of its squared norm. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read Angles Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : ℕ}

theorem analytic_character (k : ℤ) (x : ℝ) : AnalyticAt ℝ (harmonic k) x := by
  have h : AnalyticAt ℝ (fun t : ℝ => freq k*t) x :=
    analyticAt_const.fun_mul (Complex.ofRealCLM.analyticAt _)
  have he : AnalyticAt ℝ Complex.exp (freq k*x) := analyticAt_cexp.restrictScalars
  rw [show harmonic k=Complex.exp ∘ (fun t : ℝ => freq k*t) by funext t; exact char_eq k t]
  exact he.comp (f := fun t : ℝ => freq k*t) h

theorem analytic_square (v : Fin q → E) :
    AnalyticOnNhd ℝ (fun t => (↑(‖series 0 v t‖^2) : ℂ)) univ := by
  intro x _
  simp_rw [series_square]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analytic_character _ _).fun_mul analyticAt_const

theorem exists_wave (v : Fin q → E) (hv : ∑ j, ‖v j‖^2=1)
    {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) :
    ∃ t ∈ s, 0 < ‖series 0 v t‖^2 := by
  by_contra! h
  obtain ⟨t,ht⟩ := hn
  have he : (fun x => (↑(‖series 0 v x‖^2) : ℂ)) = fun _ => (0:ℂ) := by
    apply (analytic_square v).eq_of_eventuallyEq analyticOnNhd_const (z₀ := t)
    filter_upwards [hs.mem_nhds ht] with x hx
    rw [le_antisymm (h x hx) (sq_nonneg _),Complex.ofReal_zero]
  have hz : (fun t => ‖series 0 v t‖^2) = fun _ => (0:ℝ) := by
    funext x
    exact Complex.ofReal_eq_zero.mp (congrFun he x)
  have hi := Angles.parseval v
  rw [hz,integral_zero,hv] at hi
  norm_num at hi

end ModularTime.Gowdy.HistoryReader.Spectral
