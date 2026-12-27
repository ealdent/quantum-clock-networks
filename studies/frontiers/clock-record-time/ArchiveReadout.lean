import Frontiers.clock_record_time.extensions.ArchiveOptimal

/-! Random relabelling cannot help a common archive. A single fixed
maximally entangled state with a choice of two projective measurements
reaches both unit scores. This is a test of steering, independent of dates. -/
namespace ReaderArchive
open Matrix
open scoped ComplexOrder
noncomputable section

variable {Λ : Type*} [Fintype Λ]

structure Response (Λ : Type*) where
  p : Λ → Label → ℝ
  positive : ∀ i l, 0 ≤ p i l
  total : ∀ i, ∑ l, p i l = 1

def randomScore (ρ : Λ → M) (a : Bool) (q : Response Λ) : ℝ :=
  ∑ i, ∑ l, q.p i l * reward (ρ i) a l

theorem deterministic (ρ : Λ → M) (a : Bool) (q : Response Λ) :
    ∃ f, randomScore ρ a q ≤ score ρ a f := by
  have choose (i : Λ) := Finset.exists_max_image Finset.univ (reward (ρ i) a)
    Finset.univ_nonempty
  choose f _ best using choose
  refine ⟨f, Finset.sum_le_sum fun i _ => ?_⟩
  calc
    _ ≤ ∑ l, q.p i l * reward (ρ i) a (f i) :=
      Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (best i l hl) (q.positive i l)
    _ = _ := by rw [← Finset.sum_mul, q.total, one_mul]

theorem random_frontier {ρ : Λ → M} (h : Archive ρ) (q r : Response Λ) :
    max (4 * randomScore ρ true q - 3) 0 ^ 2 +
      max (4 * randomScore ρ false r - 3) 0 ^ 2 ≤ 1 := by
  obtain ⟨f,hf⟩ := deterministic ρ true q
  obtain ⟨g,hg⟩ := deterministic ρ false r
  have mono (x y : ℝ) (le : x ≤ y) : max (4*x-3) 0 ^ 2 ≤ max (4*y-3) 0 ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _
  exact (add_le_add (mono _ _ hf) (mono _ _ hg)).trans (frontier h f g)

theorem no_two_perfect {ρ : Λ → M} (h : Archive ρ) (q r : Response Λ)
    (a : randomScore ρ true q = 1) (b : randomScore ρ false r = 1) : False := by
  have d := random_frontier h q r
  rw [a,b] at d
  norm_num at d

theorem ket_norm (a : Bool) (l : Label) : (star (ket a l)) ⬝ᵥ ket a l = 2 := by
  rcases l with ⟨b,s⟩
  cases b <;> cases a <;> fin_cases s <;>
    norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ket, angle, sign,
      Complex.I_mul_I]

theorem projection (a : Bool) (l : Label) : projector a l * projector a l = projector a l := by
  unfold projector
  rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, ket_norm,
    vecMulVec_smul, smul_smul, smul_smul]
  norm_num

set_option maxHeartbeats 1000000 in
theorem complete (a : Bool) : ∑ l, projector a l = (1 : M) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases a <;> cases i <;> cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [projector, Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec, ket, sign,
      angle, Matrix.one_apply, Complex.I_mul_I]

theorem trace_one (a : Bool) (l : Label) : (projector a l).trace = 1 := by
  rw [projector, trace_smul, trace_vecMulVec, dotProduct_comm, ket_norm, smul_eq_mul]
  norm_num

/-- The normalized paired pure state in a common basis. -/
def omega (i : Label × Label) : ℂ := if i.1 = i.2 then 1/2 else 0

theorem omega_real (i) : star (omega i) = omega i := by
  unfold omega
  split
  · rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
  · exact star_zero _

theorem stationary (penalty : Label × Label → ℂ)
    (zero : ∀ i, penalty (i,i) = 0) : diagonal penalty *ᵥ omega = 0 := by
  ext ⟨i,j⟩
  rw [mulVec_diagonal]
  by_cases h : i = j
  · subst j
    simp [zero]
  · simp [omega,h]

theorem unit_omega : (star omega) ⬝ᵥ omega = 1 := by
  have r : star omega = omega := funext omega_real
  rw [r]
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, omega]

/-- Partial trace after a measurement on the first register. -/
def message (T : M) : M := Matrix.of fun i j =>
  ∑ a, ∑ b, T a b * omega (b,i) * star (omega (a,j))

theorem prepare (T : M) : message Tᵀ = (1/4 : ℂ) • T := by
  ext i j
  simp only [message, of_apply, omega_real]
  simp [omega, mul_ite, ite_mul]
  ring

/-- A separate valid measurement for each setting on the first half.
The same state and the same target tests apply in all trials. -/
theorem readout (a : Bool) :
    (∀ l, (projector a l)ᵀ.PosSemidef ∧
      (projector a l)ᵀ * (projector a l)ᵀ = (projector a l)ᵀ) ∧
    (∑ l, (projector a l)ᵀ) = 1 ∧
    Archive (fun l => message (projector a l)ᵀ) ∧
    score (fun l => message (projector a l)ᵀ) a id = 1 := by
  refine ⟨fun l => ⟨(projector_pos a l).transpose, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← transpose_mul, projection]
  · rw [← Matrix.transpose_sum, complete, transpose_one]
  · intro i
    rw [prepare]
    exact (projector_pos _ _).smul (show (0:ℂ) ≤ 1/4 by rw [Complex.nonneg_iff]; norm_num)
  · simp only [prepare, ← Finset.smul_sum, complete]
  · simp only [score, reward, id, prepare, Matrix.mul_smul, projection, trace_smul,
      trace_one, smul_eq_mul, mul_one]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

end
end ReaderArchive
