import ModularTime.BackInduction

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

theorem real_one (A : Detector H) : RealThrough A.amp 1 := by
  intro w hw
  match w with
  | [] => simp
  | [t] => rw [A.positive,Complex.ofReal_im]
  | _::_::_ => simp at hw

theorem first_one (e : AllYes A.amp B.amp m) (le : 1 ≤ m) :
    Agree A.amp B.amp 1 := by
  intro w hw
  match w with
  | [] => simp
  | [t] =>
    obtain h := e [t] le
    simp only [A.positive,B.positive,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg (_:ℝ))] at h
    rw [A.positive,B.positive]
    apply congrArg Complex.ofReal
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with a|a
    · exact a
    · linarith [sq_nonneg ‖A.P t A.g‖,sq_nonneg ‖B.P t B.g‖]
  | _::_::_ => simp at hw

theorem dormant (s : Fixed A.amp) (z : A.amp [0]=0) (t : ℝ) (v : Word) :
    A.amp (t::v) = 0 := by
  have h : A.amp [t]=0 := by simpa [moved] using (s [0] t).trans z
  rw [A.positive,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at h
  simp [Detector.amp,Detector.state,h]

/-- Same-depth recovery. Only the reference needs a finite-dimensional realization,
translation-invariant amplitudes and line analyticity. The rival needs continuity on lines. -/
theorem detection [FiniteDimensional ℂ H] (a : Regular A.amp m)
    (s : Fixed A.amp) (b : Varies B.amp m) (e : Readings A.amp B.amp m) :
    ∃ d, Agree A.amp (orient d B.amp) m := by
  by_cases l : 1≤m
  · by_cases z : A.amp [0]=0
    · refine ⟨false,?_⟩
      intro w hw
      change A.amp w=B.amp w
      cases w with
      | nil => simp
      | cons t v =>
        have h := e.yes _ hw
        rw [dormant s z t v,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
        rw [dormant s z t v,norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)]
    · have nz : Nonzero A.amp := by
        intro n
        cases n with
        | zero => simp
        | succ n => rwa [A.repeated]
      exact recover a s b (detector_paired a e.yes) e nz A.flip B.flip A.duplicate
        (first_one e.yes l) (real_one A)
  · exact ⟨false,fun w hw => by
      have h : w=[] := List.length_eq_zero_iff.mp (by omega)
      simp [h,orient]⟩

theorem converse {f g : Table} {d} (h : Agree f (orient d g) m) :
    Readings f g m := by
  constructor
  · intro w hw
    rw [h _ hw]
    cases d <;> simp [orient]
  · intro w hw
    rw [h _ hw,h w.tail (by simp only [List.length_tail]; omega)]
    cases d <;> simp [orient,← map_sub]

end ModularTime.ReturnTest

