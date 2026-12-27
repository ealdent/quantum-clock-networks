import Frontiers.path_capacity.extensions.RemoteBorn

/-! Discarding a POVM outcome removes a positive matrix from the target marginal. Derive positivity directly by slicing a square root of the effect. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable (ρ : CMat (Fin d × J))

omit [DecidableEq J] in
theorem read_sub (F G : CMat J) : read ρ (F-G) = read ρ F - read ρ G := by
  ext i j
  simp only [read,Matrix.of_apply,Matrix.sub_apply,mul_sub,sum_sub_distrib]

omit [DecidableEq J] in
theorem read_scale (F : CMat J) (q : ℝ) : read ρ (q • F) = q • read ρ F := by
  ext i j
  simp only [read,Matrix.of_apply,Matrix.smul_apply,← Finset.smul_sum,mul_smul_comm]

def slice (S : CMat J) (a : J) : Matrix (Fin d) (Fin d × J) ℂ :=
  Matrix.of fun i z => if z.1 = i then S a z.2 else 0

omit [DecidableEq J] in
theorem sliced (S : CMat J) (a : J) (i j : Fin d) :
    (slice (d := d) S a * ρ * (slice (d := d) S a)ᴴ) i j =
    ∑ c, ∑ b, S a b * ρ (i,b) (j,c) * star (S a c) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,slice,Matrix.of_apply,conjTranspose_apply]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · apply sum_congr rfl
    intro c _
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [Finset.sum_mul]
    intro k _ h
    simp [h]
  intro k _ h
  simp [h]

omit [DecidableEq J] in
theorem factor_read (S : CMat J) : read ρ (Sᴴ*S) =
    ∑ a, slice (d := d) S a * ρ * (slice (d := d) S a)ᴴ := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [sliced]
  simp only [read,Matrix.of_apply,Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem positive_read (p : ρ.PosSemidef) {F : CMat J} (q : F.PosSemidef) :
    (read ρ F).PosSemidef := by
  have a : (CFC.sqrt F)ᴴ * CFC.sqrt F = F := by
    rw [(CFC.sqrt_nonneg F).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self F q.nonneg]
  rw [← a,factor_read,← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun _ _ => (p.mul_mul_conjTranspose_same _).nonneg

end
end RemoteTime
