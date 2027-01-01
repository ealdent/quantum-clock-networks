import Levelscourse
import Mathlib.Analysis.CStarAlgebra.Matrix

/- **Four levels, one state, many laws.** The matter has four levels with different energies. One level is coupled to the three others. Nothing is conserved by energy and coupling together, and every level occurs in the state. Still the state obeys many laws exactly, for any number of quanta and any strength of the light (`many_laws`). The coupling has the value zero twice (`d_low`, `d_high`), so it is not sharp. The state of the matter always stays orthogonal to one mixture of the three other levels, and a second law can act on this mixture in any way. -/
namespace Darkstate
open ContinuousLinearMap Nearnumber Matrix

/-- Matter with four levels. -/
abbrev Four := EuclideanSpace ℂ (Fin 4)

/-- The operator of a matrix. -/
noncomputable def op (A : Matrix (Fin 4) (Fin 4) ℂ) : Four →L[ℂ] Four := Matrix.toEuclideanCLM (𝕜 := ℂ) A

theorem op_at (A : Matrix (Fin 4) (Fin 4) ℂ) (v : Four) (i : Fin 4) : op A v i = ∑ j, A i j * v j := rfl

theorem op_self {A : Matrix (Fin 4) (Fin 4) ℂ} (e : Aᴴ = A) : adjoint (op A) = op A := by
  have k := map_star (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) A
  rw [star_eq_conjTranspose, e] at k
  exact k.symm

/-- The energies of the four levels. They are all different. -/
def level : Fin 4 → ℂ := ![0, -13, 2, 11]

/-- The energy of the matter. -/
noncomputable def h : Four →L[ℂ] Four := op (diagonal level)

/-- The coupling to the wave. The first level is coupled to the three others, with equal strength. -/
noncomputable def d : Four →L[ℂ] Four := op !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

/-- What a second law can add. It asks whether the three other levels are all in the same phase. -/
noncomputable def more : Four →L[ℂ] Four := op !![0, 0, 0, 0; 0, 1, 1, 1; 0, 1, 1, 1; 0, 1, 1, 1]

theorem h_self : adjoint h = h := op_self (by
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [level])

theorem d_self : adjoint d = d := op_self (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem more_self : adjoint more = more := op_self (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem more_ne : more ≠ 0 := fun z => by
  have := congrArg (fun A : Four →L[ℂ] Four => A (EuclideanSpace.single 1 1) 1) z
  simp [more, op_at] at this

/-- **Nothing is conserved by `h` and `d` together.** -/
theorem nothing : Levelscourse.Nothing h d := fun A a b => by
  obtain ⟨X, rfl⟩ : ∃ X, op X = A := ⟨_, (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)).apply_symm_apply A⟩
  have inj : Function.Injective op := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)).injective
  have mul : ∀ A B, op A * op B = op (A * B) := fun A B => (map_mul (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) A B).symm
  rw [h, mul, mul] at a
  rw [d, mul, mul] at b
  have a := inj a
  have b := inj b
  have diff : ∀ i j, i ≠ j → level i ≠ level j := fun i j ne => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ne | (simp only [level]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have off : ∀ i j, i ≠ j → X i j = 0 := fun i j ne => by
    have e := congrFun (congrFun a i) j
    rw [mul_diagonal, diagonal_mul] at e
    have : (level i - level j) * X i j = 0 := by linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (diff i j ne))
  have e1 := congrFun (congrFun b 0) 1
  have e2 := congrFun (congrFun b 0) 2
  have e3 := congrFun (congrFun b 0) 3
  simp [Matrix.mul_apply, Fin.sum_univ_four, off 2 1 (by decide), off 3 1 (by decide)] at e1
  simp [Matrix.mul_apply, Fin.sum_univ_four, off 1 2 (by decide), off 3 2 (by decide)] at e2
  simp [Matrix.mul_apply, Fin.sum_univ_four, off 1 3 (by decide), off 2 3 (by decide)] at e3
  refine ⟨X 0 0, ?_⟩
  have shape : X = X 0 0 • 1 := by
    ext i j
    by_cases ij : i = j
    · subst ij
      fin_cases i <;> simp [← e1, ← e2, ← e3]
    · rw [off i j ij, Matrix.smul_apply, Matrix.one_apply_ne ij, smul_zero]
  calc op X = op (X 0 0 • 1) := by rw [← shape]
    _ = X 0 0 • op 1 := map_smul (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) _ _
    _ = X 0 0 • 1 := by rw [op, map_one]

/-- The matter with one quantum less. -/
noncomputable def low : Four := !₂[0, 1 / 20, 1 / 5, -1 / 4]

/-- The matter with the middle number of quanta. -/
noncomputable def mid : Four := !₂[1, 0, 0, 0]

/-- The matter with one quantum more. -/
noncomputable def high : Four := !₂[0, 1 / 6, -1 / 9, -1 / 18]

/-- The state, without its length. It has `k`, `k + 1` or `k + 2` quanta. -/
noncomputable def raw (k : ℕ) (l : ℝ) (n : ℕ) : Four := if n = k then ((l * √((k : ℝ) + 1) : ℝ) : ℂ) • low else if n = k + 1 then mid else if n = k + 2 then ((l * √((k : ℝ) + 2) : ℝ) : ℂ) • high else 0

theorem raw_low (k : ℕ) (l : ℝ) : raw k l k = ((l * √((k : ℝ) + 1) : ℝ) : ℂ) • low := if_pos rfl
theorem raw_mid (k : ℕ) (l : ℝ) : raw k l (k + 1) = mid := by rw [raw, if_neg (by omega), if_pos rfl]
theorem raw_high (k : ℕ) (l : ℝ) : raw k l (k + 2) = ((l * √((k : ℝ) + 2) : ℝ) : ℂ) • high := by rw [raw, if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem raw_else {k n : ℕ} (l : ℝ) (a : n ≠ k) (b : n ≠ k + 1) (c : n ≠ k + 2) : raw k l n = 0 := by rw [raw, if_neg a, if_neg b, if_neg c]

theorem more_low : more low = 0 := by ext i; fin_cases i <;> simp [more, op_at, low, Fin.sum_univ_four] <;> norm_num
theorem more_mid : more mid = 0 := by ext i; fin_cases i <;> simp [more, op_at, mid, Fin.sum_univ_four]
theorem more_high : more high = 0 := by ext i; fin_cases i <;> simp [more, op_at, high, Fin.sum_univ_four] <;> norm_num
theorem d_low : d low = 0 := by ext i; fin_cases i <;> simp [d, op_at, low, Fin.sum_univ_four]; norm_num
theorem d_high : d high = 0 := by ext i; fin_cases i <;> simp [d, op_at, high, Fin.sum_univ_four]; norm_num
theorem h_mid : h mid = 0 := by ext i; fin_cases i <;> simp [h, op_at, mid, level, diagonal]
theorem low_rule : (7 : ℂ) • low - h low = d mid := by ext i; fin_cases i <;> simp [h, d, op_at, mid, low, level, diagonal, Fin.sum_univ_four] <;> norm_num
theorem high_rule : (-7 : ℂ) • high - h high = d mid := by ext i; fin_cases i <;> simp [h, d, op_at, mid, high, level, diagonal, Fin.sum_univ_four] <;> norm_num

theorem more_raw (k : ℕ) (l : ℝ) (n : ℕ) : more (raw k l n) = 0 := by
  unfold raw
  split_ifs <;> simp [more_low, more_mid, more_high]

/-- The equation without time, for the true law. -/
theorem raw_rule (k : ℕ) (l : ℝ) (n : ℕ) : ((7 * ((k : ℝ) + 1) - 7 * n : ℝ) : ℂ) • raw k l n - h (raw k l n) = (√(n : ℝ) : ℂ) • (l : ℂ) • d (raw k l (n - 1)) + (√((n : ℝ) + 1) : ℂ) • (l : ℂ) • d (raw k l (n + 1)) := by
  have dz : ∀ m, m ≠ k + 1 → d (raw k l m) = 0 := fun m hm => by
    by_cases a : m = k
    · rw [a, raw_low, map_smul, d_low, smul_zero]
    by_cases b : m = k + 2
    · rw [b, raw_high, map_smul, d_high, smul_zero]
    rw [raw_else l a hm b, map_zero]
  by_cases a : n = k
  · subst a
    rw [dz (n - 1) (by omega), raw_mid, raw_low, map_smul, ← low_rule]
    push_cast
    module
  by_cases b : n = k + 1
  · subst b
    rw [dz (k + 1 - 1) (by omega), dz (k + 1 + 1) (by omega), raw_mid, h_mid]
    push_cast
    module
  by_cases c : n = k + 2
  · subst c
    rw [dz (k + 2 + 1) (by omega), show k + 2 - 1 = k + 1 by omega, raw_mid, raw_high, map_smul, ← high_rule]
    push_cast
    module
  rw [raw_else l a b c, dz (n + 1) (by omega), dz (n - 1) (by omega)]
  simp

/-- **Four levels, one state, many laws.** The matter has four levels with different energies, and nothing is conserved by its energy and its coupling together. The wave has the frequency 7. For every number `k + 1` of quanta and every strength `l` there is a state with one exact energy. Every level of the matter occurs in it. The state obeys the true law. It also obeys every law with the energy `h + a more` and the coupling `d + b more`, for all numbers `a` and `b`, exactly and with the same total energy. So the state does not fix the law. -/
theorem many_laws (k : ℕ) {l : ℝ} (l0 : l ≠ 0) : ∃ φ : ℕ → Four, (∀ i, ∃ n, φ n i ≠ 0) ∧ ∀ a b : ℝ, Still 7 (h + (a : ℂ) • more) ((l : ℂ) • (d + (b : ℂ) • more)) (7 * ((k : ℝ) + 1)) φ := by
  set T := ∑ n ∈ Finset.range (k + 3), ‖raw k l n‖ ^ 2 with hT
  have T0 : 0 < T := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [raw_mid]
    have : mid ≠ 0 := fun z => by simpa [mid] using congrArg (fun v : Four => v 0) z
    positivity
  set c := (√T)⁻¹ with hc
  have c0 : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr T0)
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  refine ⟨fun n => (c : ℂ) • raw k l n, fun i => ?_, fun a b => ⟨?_, fun n => ?_⟩⟩
  · have r1 : √((k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hi : ∀ i, i ≠ 0 → high i ≠ 0 := fun i ne => by fin_cases i <;> first | exact absurd rfl ne | simp [high]
    by_cases i0 : i = 0
    · refine ⟨k + 1, ?_⟩
      change ((c : ℂ) • raw k l (k + 1)) i ≠ 0
      rw [raw_mid, i0]
      simpa [mid] using c0.ne'
    · refine ⟨k + 2, ?_⟩
      change ((c : ℂ) • raw k l (k + 2)) i ≠ 0
      rw [raw_high, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_ne_zero cc (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero l0 r1)) (hi i i0))
  · have e : ∑ n ∈ Finset.range (k + 3), ‖(c : ℂ) • raw k l n‖ ^ 2 = 1 := by
      have : ∀ n, ‖(c : ℂ) • raw k l n‖ ^ 2 = c ^ 2 * ‖raw k l n‖ ^ 2 := fun n => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c0.le, mul_pow]
      rw [Finset.sum_congr rfl fun n _ => this n, ← Finset.mul_sum, ← hT, hc, inv_pow, Real.sq_sqrt T0.le, inv_mul_cancel₀ T0.ne']
    rw [← e]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [raw_else l (by omega) (by omega) (by omega)]
    simp
  · have adj : adjoint ((l : ℂ) • (d + (b : ℂ) • more)) = (l : ℂ) • (d + (b : ℂ) • more) := by
      rw [LinearIsometryEquiv.map_smulₛₗ, map_add, LinearIsometryEquiv.map_smulₛₗ, d_self, more_self, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [adj]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_smul, more_raw, smul_zero, add_zero]
    have k := congrArg (fun v => (c : ℂ) • v) (raw_rule k l n)
    simp only [smul_sub, smul_add] at k
    rw [smul_comm, k, smul_comm (c : ℂ) (√(n : ℝ) : ℂ), smul_comm (c : ℂ) (√((n : ℝ) + 1) : ℂ), smul_comm (c : ℂ) (l : ℂ), smul_comm (c : ℂ) (l : ℂ)]

#print axioms op_at
#print axioms op_self
#print axioms h_self
#print axioms d_self
#print axioms more_self
#print axioms more_ne
#print axioms nothing
#print axioms raw_low
#print axioms raw_mid
#print axioms raw_high
#print axioms raw_else
#print axioms more_low
#print axioms more_mid
#print axioms more_high
#print axioms d_low
#print axioms d_high
#print axioms h_mid
#print axioms low_rule
#print axioms high_rule
#print axioms more_raw
#print axioms raw_rule
#print axioms many_laws
end Darkstate
