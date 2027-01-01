import Levelscourse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic

/- **With at most one quantum the state does not fix the law.** The matter has three levels with different energies. Its coupling has three different values, and nothing is conserved by its energy and its coupling together. So all conditions of `Stronglaw` on the matter hold. The state has at most one quantum, and it obeys many laws exactly. So a theorem like `Stronglaw.exact_law` needs a condition on the number of quanta. -/
namespace Faintlaws
open ContinuousLinearMap Nearnumber Matrix

/-- Matter with three levels. -/
abbrev Three := EuclideanSpace ℂ (Fin 3)

/-- The operator of a matrix. -/
noncomputable def op (A : Matrix (Fin 3) (Fin 3) ℂ) : Three →L[ℂ] Three := Matrix.toEuclideanCLM (𝕜 := ℂ) A

theorem op_at (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Three) (i : Fin 3) : op A v i = ∑ j, A i j * v j := rfl

theorem op_self {A : Matrix (Fin 3) (Fin 3) ℂ} (e : Aᴴ = A) : adjoint (op A) = op A := by
  have k := map_star (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) A
  rw [star_eq_conjTranspose, e] at k
  exact k.symm

/-- The energy of the matter. The levels have the energies 0, -10 and 15. -/
noncomputable def h : Three →L[ℂ] Three := op !![0, 0, 0; 0, -10, 0; 0, 0, 15]

/-- The coupling to the wave. -/
noncomputable def d : Three →L[ℂ] Three := op !![0, 3, 4; 3, 0, 0; 4, 0, 0]

/-- What a second law can add. -/
noncomputable def more : Three →L[ℂ] Three := op !![0, 0, 0; 0, 9, 12; 0, 12, 16]

theorem h_self : adjoint h = h := op_self (by ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem d_self : adjoint d = d := op_self (by ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem more_self : adjoint more = more := op_self (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem more_ne : more ≠ 0 := fun z => by
  have := congrArg (fun A : Three →L[ℂ] Three => A (EuclideanSpace.single 1 1) 1) z
  simp [more, op_at] at this

/-- The three states that belong to the values of the coupling. -/
noncomputable def own : Fin 3 → Three
  | 0 => !₂[0, 4, -3]
  | 1 => !₂[5, 3, 4]
  | 2 => !₂[-5, 3, 4]

/-- The values of the coupling. They are all different. -/
def value : Fin 3 → ℂ
  | 0 => 0
  | 1 => 5
  | 2 => -5

theorem value_diff : Function.Injective value := fun i j e => by
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [value] at e)

theorem own_rule (k : Fin 3) : d (own k) = value k • own k := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [d, op_at, own, value, Fin.sum_univ_three] <;> norm_num

/-- **The coupling is sharp.** -/
theorem sharp : Levelscourse.Sharp d := by
  have ne : ∀ k, own k ≠ 0 := fun k z => by
    have a := congrArg (fun v : Three => v 1) z
    fin_cases k <;> simp [own] at a
  have free : LinearIndependent ℂ own := Module.End.eigenvectors_linearIndependent' (d : Three →ₗ[ℂ] Three) value value_diff own fun k => ⟨Module.End.mem_eigenspace_iff.mpr (own_rule k), ne k⟩
  refine Levelscourse.simple (basisOfLinearIndependentOfCardEqFinrank free (by simp)) value_diff fun k => ?_
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact own_rule k

/-- **Nothing is conserved by `h` and `d` together.** -/
theorem nothing : Levelscourse.Nothing h d := fun A a b => by
  obtain ⟨X, rfl⟩ : ∃ X, op X = A := ⟨_, (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).apply_symm_apply A⟩
  have inj : Function.Injective op := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).injective
  have mul : ∀ A B, op A * op B = op (A * B) := fun A B => (map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) A B).symm
  rw [h, mul, mul] at a
  rw [d, mul, mul] at b
  have a := fun i j => congrFun (congrFun (inj a) i) j
  have b := fun i j => congrFun (congrFun (inj b) i) j
  have a01 := a 0 1
  have a02 := a 0 2
  have a10 := a 1 0
  have a12 := a 1 2
  have a20 := a 2 0
  have a21 := a 2 1
  have b01 := b 0 1
  have b02 := b 0 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at a01 a02 a10 a12 a20 a21 b01 b02
  have x12 : X 1 2 = 0 := by linear_combination a12 / 25
  have x21 : X 2 1 = 0 := by linear_combination -a21 / 25
  rw [x21] at b01
  rw [x12] at b02
  refine ⟨X 0 0, ?_⟩
  have shape : X = X 0 0 • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a01, a02, a10, a20, x12, x21]
    · linear_combination -b01 / 3
    · linear_combination -b02 / 4
  calc op X = op (X 0 0 • 1) := by rw [← shape]
    _ = X 0 0 • op 1 := map_smul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) _ _
    _ = X 0 0 • 1 := by rw [op, map_one]

/-- The matter with no quantum. -/
noncomputable def none : Three := !₂[1, 0, 0]

/-- The matter with one quantum. -/
noncomputable def one : Three := !₂[0, 1 / 3, -1 / 4]

theorem more_none : more none = 0 := by ext i; fin_cases i <;> simp [more, op_at, none, Fin.sum_univ_three]
theorem more_one : more one = 0 := by ext i; fin_cases i <;> simp [more, op_at, one, Fin.sum_univ_three] <;> norm_num
theorem d_one : d one = 0 := by ext i; fin_cases i <;> simp [d, op_at, one, Fin.sum_univ_three]; norm_num
theorem h_none : h none = 0 := by ext i; fin_cases i <;> simp [h, op_at, none, Fin.sum_univ_three]
theorem one_rule : -one - h one = d none := by ext i; fin_cases i <;> simp [h, d, op_at, none, one, Fin.sum_univ_three] <;> norm_num

/-- The state, without its length. -/
noncomputable def raw (l : ℝ) : ℕ → Three
  | 0 => none
  | 1 => (l : ℂ) • one
  | _ + 2 => 0

theorem more_raw (l : ℝ) : ∀ n, more (raw l n) = 0
  | 0 => more_none
  | 1 => by rw [raw, map_smul, more_one, smul_zero]
  | _ + 2 => map_zero _

theorem raw_rule (l : ℝ) : ∀ n : ℕ, ((0 - 1 * n : ℝ) : ℂ) • raw l n - h (raw l n) = (√(n : ℝ) : ℂ) • (l : ℂ) • d (raw l (n - 1)) + (√((n : ℝ) + 1) : ℂ) • (l : ℂ) • d (raw l (n + 1))
  | 0 => by simp [raw, h_none, d_one]
  | 1 => by
    have k := congrArg (fun v => (l : ℂ) • v) one_rule
    simp only [smul_sub, smul_neg] at k
    simp [raw, ← k]
  | 2 => by simp [raw, d_one]
  | n + 3 => by simp [raw]

/-- **At most one quantum, and many laws.** The wave has the frequency 1 and the whole has the energy zero. For every strength `l` there is a state that obeys every law with the energy `h + a more` and the coupling `d + b more` exactly. -/
theorem many_laws (l : ℝ) : ∃ φ : ℕ → Three, (∀ n, 2 ≤ n → φ n = 0) ∧ ∀ a b : ℝ, Still 1 (h + (a : ℂ) • more) ((l : ℂ) • (d + (b : ℂ) • more)) 0 φ := by
  set T := ∑ n ∈ Finset.range 2, ‖raw l n‖ ^ 2 with hT
  have T0 : 0 < T := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have : raw l 0 ≠ 0 := fun z => by simpa [raw, none] using congrArg (fun v : Three => v 0) z
    positivity
  set c := (√T)⁻¹ with hc
  have c0 : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr T0)
  have far : ∀ n, 2 ≤ n → raw l n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  refine ⟨fun n => (c : ℂ) • raw l n, fun n hn => by simp only [far n hn, smul_zero], fun a b => ⟨?_, fun n => ?_⟩⟩
  · have e : ∑ n ∈ Finset.range 2, ‖(c : ℂ) • raw l n‖ ^ 2 = 1 := by
      have : ∀ n, ‖(c : ℂ) • raw l n‖ ^ 2 = c ^ 2 * ‖raw l n‖ ^ 2 := fun n => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c0.le, mul_pow]
      rw [Finset.sum_congr rfl fun n _ => this n, ← Finset.mul_sum, ← hT, hc, inv_pow, Real.sq_sqrt T0.le, inv_mul_cancel₀ T0.ne']
    rw [← e]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [far n hn]
    simp
  · have adj : adjoint ((l : ℂ) • (d + (b : ℂ) • more)) = (l : ℂ) • (d + (b : ℂ) • more) := by
      rw [LinearIsometryEquiv.map_smulₛₗ, map_add, LinearIsometryEquiv.map_smulₛₗ, d_self, more_self, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [adj]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_smul, more_raw, smul_zero, add_zero]
    have k := congrArg (fun v => (c : ℂ) • v) (raw_rule l n)
    simp only [smul_sub, smul_add] at k
    rw [smul_comm, k, smul_comm (c : ℂ) (√(n : ℝ) : ℂ), smul_comm (c : ℂ) (√((n : ℝ) + 1) : ℂ), smul_comm (c : ℂ) (l : ℂ), smul_comm (c : ℂ) (l : ℂ)]

#print axioms op_at
#print axioms op_self
#print axioms h_self
#print axioms d_self
#print axioms more_self
#print axioms more_ne
#print axioms value_diff
#print axioms own_rule
#print axioms sharp
#print axioms nothing
#print axioms more_none
#print axioms more_one
#print axioms d_one
#print axioms h_none
#print axioms one_rule
#print axioms more_raw
#print axioms raw_rule
#print axioms many_laws
end Faintlaws
