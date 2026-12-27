import Frontiers.path_capacity.extensions.ClockFilter

/-! There is always a heralded realization. The largest eigenvalue controls the best possible fraction of accepted trials. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

open SignalRead

theorem gain_iff {M : CMat J} (h : M.IsHermitian) (q : ℝ) :
    (1 - q • M).PosSemidef ↔ ∀ a, q*h.eigenvalues a ≤ 1 := by
  let V := h.eigenvectorUnitary
  let f := fun i => 1 - q*h.eigenvalues i
  have e : (1 - q • M) = V.val * D f * V.valᴴ := by
    have a : D f = 1 - q • D h.eigenvalues := by
      ext i j
      by_cases p : i = j
      · simp [f,D,p,Complex.real_smul]
      simp [D,p]
    rw [a,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,right,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun X => 1 - q • X) (spec h)
  rw [e]
  constructor
  · intro b
    have m := b.conjTranspose_mul_mul_same V.val
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,SignalRead.left,Matrix.one_mul,Matrix.mul_assoc,
      SignalRead.left,Matrix.mul_one] at m
    intro i
    have z : 0 ≤ (f i : ℂ) := Matrix.posSemidef_diagonal_iff.mp m i
    have t := (Complex.nonneg_iff.mp z).1
    simpa [f,sub_nonneg] using t
  exact fun z => inBasis_pos V (fun i => sub_nonneg.mpr (z i))

variable (C : Clock d) (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem spectrum_sum : (∑ a, (positive C μ Set.univ).isHermitian.eigenvalues a) =
    (C.active.card:ℝ) := by
  have t := (positive C μ Set.univ).isHermitian.trace_eq_sum_eigenvalues
  have e : (screen C μ Set.univ).trace = (C.active.card:ℂ) := by
    simp [screen,weight,density,trace,wave]
  rw [e] at t
  have r := congrArg Complex.re t.symm
  simpa only [Complex.re_sum,Complex.ofReal_re,Complex.natCast_re] using r

theorem nonempty : C.active.Nonempty := by
  by_contra n
  have z (i) : C.p i = 0 :=
    (C.pos i).eq_or_lt.resolve_right (fun p => n ⟨_,C.occupied p⟩) |>.symm
  have h := C.total
  simp [z] at h

theorem universal : possibleAt C μ (1 / (C.active.card:ℝ)) := by
  have k : 0 < (C.active.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty C)
  rw [filter_iff,fits,gain_iff (positive C μ Set.univ).isHermitian]
  refine ⟨by positivity,fun a => ?_⟩
  have e := single_le_sum (f := (positive C μ Set.univ).isHermitian.eigenvalues)
    (fun i _ => (positive C μ Set.univ).eigenvalues_nonneg i) (mem_univ a)
  rw [spectrum_sum] at e
  rw [one_div,inv_mul_le_iff₀ k,mul_one]
  exact e

end
end RemoteTime
