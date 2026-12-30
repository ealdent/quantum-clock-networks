import ModularTime.LineSpill

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {R : Realization D H}

/-- Any transitive family of symmetries of the measurements. Under the
simple-line condition a fixed real vector perpendicular to g is along ig. -/
structure Action (S : Type*) (R : Realization D H) where
  label : S → X → X
  trans : ∀ x y, ∃ s, label s x = y
  U : S → H ≃ₗᵢ[ℝ] H
  steady : ∀ s, U s (R.W D.g) = R.W D.g
  complex : ∀ s u, U s (R.J u) = R.J (U s u)
  move : ∀ s t x, U s (R.P t x) = R.P (label s t) (U s x)
  rotate : S → K ≃ₗᵢ[ℝ] K
  onK : ∀ s x, U s (R.W x) = R.W (rotate s x)
  onA : ∀ s t x, rotate s (D.A t x) = D.A (label s t) (rotate s x)
  factor : ∀ s t, rotate s (D.b t) = D.b (label s t)
  simple : ∀ v, (∀ i, U i v = v) → ⟪R.W D.g,v⟫_ℝ = 0 → ∃ c : ℝ, v = c • R.e

namespace Action
variable (B : Action S R)

theorem e_fixed (s : S) : B.U s R.e = R.e := by
  rw [Realization.e,B.complex,B.steady]

theorem h_moves (s : S) (t : X) : B.U s (R.h t) = R.h (B.label s t) := by
  have m := (B.rotate s).norm_map (D.b t)
  rw [B.factor] at m
  simp only [Realization.h,Realization.leak,map_smul,map_sub,B.move,B.onK,B.onA,B.factor,m]

include B in
theorem const (t u : X) : ⟪R.e,R.h t⟫_ℝ = ⟪R.e,R.h u⟫_ℝ := by
  obtain ⟨s,rfl⟩ := B.trans t u
  rw [← B.h_moves,← B.e_fixed s,(B.U s).inner_map_map,B.e_fixed]

include B in
theorem calibration [CompleteSpace H] (t : X) :
    IsGLB (averages (kernel R.h)) (⟪R.e,R.h t⟫_ℝ^2) := by
  letI : Nonempty X := ⟨t⟩
  refine read_square R.h B.U (fun i x => ⟨B.label i x,(B.h_moves i x).symm⟩)
    (R.W D.g) R.e ?_ B.simple (fun x => R.hidden x D.g) _ (fun x => B.const x t)
  rw [Realization.e,R.J.norm_map,R.W.norm_map,D.unit]

include B in
/-- The unknown part of every first-vector Gram entry is the same signed
multiple of a known row. The square of that multiple is a kernel infimum. -/
theorem sign [CompleteSpace H] (t : X) :
    ∃ c : ℝ, |c| ≤ 1 ∧ IsGLB (averages (kernel R.h)) (c^2) ∧
      ∀ x y, ⟪R.J (R.W (D.v x)),R.W (D.v y)⟫_ℝ = c * ⟪D.b x,D.v y⟫_ℝ := by
  refine ⟨⟪R.e,R.h t⟫_ℝ,?_,B.calibration t,?_⟩
  · have k := abs_real_inner_le_norm R.e (R.h t)
    simpa only [Realization.e,R.normalized,R.J.norm_map,R.W.norm_map,D.unit,one_mul] using k
  intro x y
  rw [R.imaginary,B.const x t]

end Action

end ModularTime.HiddenLine

