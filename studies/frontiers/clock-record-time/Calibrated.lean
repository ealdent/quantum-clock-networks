import Frontiers.clock_record_time.extensions.ArchiveReadout

/-! Return to the computational basis in which the clock and material
bits agree. The unnormalized Hadamard acts on the second factor. -/
namespace ReaderArchive
open Matrix ClockRead
open scoped ComplexOrder
noncomputable section

def H : M := Matrix.of fun i j =>
  if i.2 = j.2 then (if i.1 && j.1 then -1 else 1) else 0

theorem adjoint_H : Hᴴ = H := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k <;> fin_cases j <;> fin_cases l <;> simp [H]

theorem HH : H * H = (2:ℂ) • (1 : M) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [H, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

def rotate (T : M) : M := (1/2:ℂ) • (H * T * H)

theorem rotate_pos {T : M} (h : T.PosSemidef) : (rotate T).PosSemidef := by
  have p := h.mul_mul_conjTranspose_same H
  rw [adjoint_H] at p
  exact p.smul (show (0:ℂ) ≤ 1/2 by rw [Complex.nonneg_iff]; norm_num)

theorem rotate_mul (S T : M) : rotate S * rotate T = rotate (S*T) := by
  have a : H * S * H * (H * T * H) = (2:ℂ) • (H * (S*T) * H) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (H*S) H H, HH]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_assoc]
  rw [rotate, rotate, rotate, Matrix.smul_mul, Matrix.mul_smul, a, smul_smul, smul_smul]
  norm_num

theorem involution (T : M) : rotate (rotate T) = T := by
  have a : H * (H * T * H) * H = (4:ℂ) • T := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, HH, Matrix.mul_assoc _ H H, HH]
    rw [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul]
    norm_num
  rw [rotate, rotate, Matrix.mul_smul, Matrix.smul_mul, a, smul_smul, smul_smul]
  norm_num

theorem rotate_one : rotate 1 = 1 := by
  rw [rotate, mul_one, HH, smul_smul]
  norm_num

theorem rotate_trace (T : M) : (rotate T).trace = T.trace := by
  rw [rotate, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, HH, Matrix.smul_mul, one_mul,
    trace_smul, smul_smul]
  norm_num

theorem rotate_sum {L : Type*} [Fintype L] (f : L → M) :
    ∑ l, rotate (f l) = rotate (∑ l, f l) := by
  simp only [rotate, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

def row (a : Bool) (l : Label) : Point :=
  let i : Fin 2 := if l.1 then 1 else 0
  if a then cycleA (if l.2 = 0 then (if l.1 then 1 else 0) else (if l.1 then 3 else 2))
  else grid l.2 i

def phase (p : Point) (i : Label) : ℂ :=
  (Complex.I ^ p.1.val) ^ i.2.val * if i.1 then Complex.I ^ p.2.val else 1

theorem tables (a : Bool) (l : Label) : H *ᵥ ket a l = phase (row a l) := by
  rcases l with ⟨b,s⟩
  funext ⟨r,t⟩
  cases a <;> cases b <;> cases r <;> fin_cases s <;> fin_cases t <;>
    norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, H, ket,
      row, angle, sign, cycleA, grid, phase, pow_succ, Complex.I_mul_I,
      show (2 * 2 : Fin 4) = 0 by decide, show (2 * 3 : Fin 4) = 2 by decide]

def target (a : Bool) (l : Label) : M :=
  (1/4:ℂ) • vecMulVec (phase (row a l)) (star (phase (row a l)))

theorem calibrated (a : Bool) (l : Label) : rotate (projector a l) = target a l := by
  have t : star (ket a l) ᵥ* H = star (phase (row a l)) := by
    rw [← tables, star_mulVec, adjoint_H]
  rw [rotate, projector, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    tables, t, smul_smul, target]
  norm_num

theorem target_pos (a : Bool) (l : Label) : (target a l).PosSemidef := by
  rw [← calibrated]
  exact rotate_pos (projector_pos _ _)

theorem target_projection (a : Bool) (l : Label) :
    target a l * target a l = target a l := by
  rw [← calibrated, rotate_mul, projection]

theorem target_complete (a : Bool) : ∑ l, target a l = 1 := by
  simp only [← calibrated, rotate_sum, complete, rotate_one]

theorem target_trace (a : Bool) (l : Label) : (target a l).trace = 1 := by
  rw [← calibrated, rotate_trace, trace_one]

variable {Λ : Type*} [Fintype Λ]
def test (ρ : Λ → M) (a : Bool) (f : Λ → Label) : ℝ :=
  ∑ i, (target a (f i) * ρ i).trace.re

theorem rotate_archive {ρ : Λ → M} (h : Archive ρ) : Archive (fun i => rotate (ρ i)) := by
  refine ⟨fun i => rotate_pos (h.positive i), ?_⟩
  rw [rotate_sum, h.total, rotate, Matrix.mul_smul, Matrix.smul_mul, mul_one, HH]
  simp only [smul_smul]
  norm_num

theorem test_eq (ρ : Λ → M) (a : Bool) (f : Λ → Label) :
    test ρ a f = score (fun i => rotate (ρ i)) a f := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reward, ← rotate_trace (projector a (f i) * rotate (ρ i)), ← rotate_mul,
    involution, calibrated]

theorem tested_frontier {ρ : Λ → M} (h : Archive ρ) (f g : Λ → Label) :
    max (4 * test ρ true f - 3) 0 ^ 2 + max (4 * test ρ false g - 3) 0 ^ 2 ≤ 1 := by
  rw [test_eq, test_eq]
  exact frontier (rotate_archive h) f g

theorem tested_attainment {x y : ℝ} (d : x^2 + y^2 ≤ 1) :
    ∃ ρ : Six → M, Archive ρ ∧ test ρ true (reports true) = (3+x)/4 ∧
      test ρ false (reports false) = (3+y)/4 := by
  refine ⟨_, rotate_archive (six_archive d), ?_, ?_⟩ <;>
    simp only [test_eq, involution, six_scores d, ↓reduceIte, Bool.false_eq_true]

/-- Both choices use the same paired source, the same computational
coordinates, and the conjugate of the target basis on the clock. -/
theorem perfect_reading (a : Bool) :
    (∀ l, (target a l)ᵀ.PosSemidef ∧ (target a l)ᵀ * (target a l)ᵀ = (target a l)ᵀ) ∧
    (∑ l, (target a l)ᵀ) = 1 ∧ Archive (fun l => message (target a l)ᵀ) ∧
    test (fun l => message (target a l)ᵀ) a id = 1 := by
  refine ⟨fun l => ⟨(target_pos a l).transpose, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← transpose_mul, target_projection]
  · rw [← Matrix.transpose_sum, target_complete, transpose_one]
  · intro i
    rw [prepare]
    exact (target_pos _ _).smul (show (0:ℂ) ≤ 1/4 by rw [Complex.nonneg_iff]; norm_num)
  · simp only [prepare, ← Finset.smul_sum, target_complete]
  · simp only [test, id, prepare, Matrix.mul_smul, target_projection, trace_smul,
      target_trace, smul_eq_mul, mul_one]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

end
end ReaderArchive
