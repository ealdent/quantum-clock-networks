import ModularTime.Align

/-! At a nonzero line use the simple tangent estimate. At zero the
vanishing dual coefficient cancels one power of phase displacement. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

variable {a : J → ℂ}

theorem local_phase (c : cuts B F T) (n : Squares.noSquares (hull F T))
    (h : closedUnderNeg F) (p : ∀ v, v-B v ∈ hull F T)
    (s : ∀ j, F j ≠ 0 → sharp F T j) (g : singles F T w a)
    (l : F w ≠ 0) (o : J) (i : Dates.Sites d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ z ∈ torus J, z o = line F T i o →
      ‖z-line F T i‖ ≤ ε → ‖z-line F T i‖*‖dot a z‖ ≤ C*‖B z‖ := by
  by_cases f : F i = 0
  · have y : line F T i = 1 := by funext j;simp [line,f,turn,phase]
    have zero : B 1 = 0 := y ▸ c.on_line i
    have killed : dot a 1 = 0 := y ▸ g.2 i (fun u => l (u ▸ f))
    obtain ⟨C,k,b⟩ := center c n h p zero o
    rw [y]
    refine ⟨(‖dot a‖+1)*(2*C*(2+‖B‖)),min 1 (1/(2*C)),by positivity,
      by positivity,fun z m v t => ?_⟩
    rw [le_min_iff,le_div_iff₀ (by positivity)] at t
    have e := b z m v t.1
    have q : ‖z-1‖^2 ≤ 2*C*(2+‖B‖)*‖B z‖ := by
      linarith [mul_le_mul_of_nonneg_right t.2 (sq_nonneg ‖z-1‖)]
    have w := (dot a).le_opNorm (z-1)
    rw [map_sub,killed,sub_zero] at w
    apply (mul_le_mul_of_nonneg_left w (norm_nonneg _)).trans
    rw [show ‖z-1‖*(‖dot a‖*‖z-1‖) = ‖dot a‖*‖z-1‖^2 by ring, mul_assoc (‖dot a‖+1)]
    exact mul_le_mul (by linarith) q (sq_nonneg _) (by positivity)
  obtain ⟨C,k,b⟩ := transverse c (s i f) o
  refine ⟨2*C*(‖dot a‖+1),1/(2*C),by positivity,by positivity,fun z m v t => ?_⟩
  rw [le_div_iff₀ (by positivity)] at t
  have q : ‖z-line F T i‖ ≤ 2*C*‖B z‖ := by
    linarith [b z m v,mul_le_mul_of_nonneg_right t (norm_nonneg (z-line F T i))]
  have w := ((dot a).le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) (small m))
  rw [mul_right_comm (2*C)]
  exact mul_le_mul q (by linarith) (norm_nonneg _) (by positivity)

end
end ModularTime.Traces
