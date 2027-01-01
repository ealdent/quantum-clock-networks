import TorusMotionNormBase

/-! # Normalized L² inequalities for scalar, vector and tensor fields on the torus

Scalar Cauchy–Schwarz controls each entry. Finite Cauchy–Schwarz combines
the entries into rows and the rows into tensors without a dimension factor. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem L_cs (f g : R) : |avg (f * g)| ≤ L f * L g := by
  apply le_of_sq_le_sq _ (mul_nonneg (L_nonneg f) (L_nonneg g))
  rw [sq_abs, mul_pow, L_sq, L_sq, ← sq f, ← sq g]
  exact KernelTrace.cauchy f g

private theorem sum_cs {p q t : I → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eu : u ^ 2 = ∑ i, p i ^ 2) (ev : v ^ 2 = ∑ i, q i ^ 2)
    (h : ∀ i, |t i| ≤ p i * q i) : |∑ i, t i| ≤ u * v := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  apply le_of_sq_le_sq _ (mul_nonneg hu hv)
  rw [mul_pow, eu, ev]
  exact sum_mul_sq_le_sq_mul_sq univ p q

theorem W_cs (v w : Vec R) : |avg (dot v w)| ≤ W v * W w := by
  rw [dot, map_sum]
  exact sum_cs (W_nonneg v) (W_nonneg w) (W_sq_sum v) (W_sq_sum w)
    (fun i => L_cs (v i) (w i))

theorem M_cs (A B : Tensor R) : |avg (pair A B)| ≤ M A * M B := by
  change |avg (∑ i, dot (A i) (B i))| ≤ _
  rw [map_sum]
  exact sum_cs (M_nonneg A) (M_nonneg B) (M_sq_sum A) (M_sq_sum B)
    (fun i => W_cs (A i) (B i))

theorem L_one : L 1 = 1 := by rw [L, one_mul, avg_one, Real.sqrt_one]

theorem L_mean (f : R) : |avg f| ≤ L f := by
  simpa only [mul_one, L_one] using L_cs f 1

theorem L_add (f g : R) : L (f + g) ≤ L f + L g := by
  apply le_of_sq_le_sq _ (add_nonneg (L_nonneg f) (L_nonneg g))
  rw [L_sq, add_mul, mul_add, mul_add, mul_comm g f, map_add, map_add, map_add,
    ← L_sq, ← L_sq]
  linarith only [(le_abs_self _).trans (L_cs f g)]

theorem W_add (v w : Vec R) : W (v + w) ≤ W v + W w := by
  apply le_of_sq_le_sq _ (add_nonneg (W_nonneg v) (W_nonneg w))
  rw [W_sq, dot_add, dot_comm (v + w) v, dot_comm (v + w) w, dot_add, dot_add,
    dot_comm w v, map_add, map_add, map_add, ← W_sq, ← W_sq]
  linarith only [(le_abs_self _).trans (W_cs v w)]

theorem M_add (A B : Tensor R) : M (A + B) ≤ M A + M B := by
  apply le_of_sq_le_sq _ (add_nonneg (M_nonneg A) (M_nonneg B))
  rw [M_sq, pair_add, pair_comm (A + B) A, pair_comm (A + B) B, pair_add, pair_add,
    pair_comm B A, map_add, map_add, map_add, ← M_sq, ← M_sq]
  linarith only [(le_abs_self _).trans (M_cs A B)]

theorem L_smul (r : ℝ) (f : R) : L (r • f) = |r| * L f := by
  apply (sq_eq_sq₀ (L_nonneg _) (mul_nonneg (abs_nonneg r) (L_nonneg f))).mp
  rw [L_sq, mul_pow, sq_abs, L_sq, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, sq, mul_assoc]

theorem W_smul (r : ℝ) (v : Vec R) : W (r • v) = |r| * W v := by
  apply (sq_eq_sq₀ (W_nonneg _) (mul_nonneg (abs_nonneg r) (W_nonneg v))).mp
  simp only [W_sq_sum, Pi.smul_apply, L_smul, mul_pow, mul_sum]

theorem M_smul (r : ℝ) (A : Tensor R) : M (r • A) = |r| * M A := by
  apply (sq_eq_sq₀ (M_nonneg _) (mul_nonneg (abs_nonneg r) (M_nonneg A))).mp
  simp only [M_sq_sum, Pi.smul_apply, W_smul, mul_pow, mul_sum]

theorem L_mono {f g : R} (h : ∀ x, |eval x f| ≤ |eval x g|) : L f ≤ L g := by
  apply Real.sqrt_le_sqrt
  apply KernelTrace.mean_mono
  intro x
  rw [map_mul, map_mul, ← sq, ← sq]
  exact sq_le_sq.mpr (h x)

theorem L_mul {a : ℝ} {f : R} (h : ∀ x, |eval x f| ≤ a) (g : R) :
    L (f * g) ≤ a * L g := by
  have ha := (abs_nonneg _).trans (h 0)
  calc
    L (f * g) ≤ L (a • g) := by
      apply L_mono
      intro x
      rw [map_mul, map_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
    _ = a * L g := by rw [L_smul, abs_of_nonneg ha]

theorem W_mul {a : ℝ} {f : R} (h : ∀ x, |eval x f| ≤ a) (v : Vec R) :
    W (f • v) ≤ a * W v := by
  apply le_of_sq_le_sq _ (mul_nonneg ((abs_nonneg _).trans (h 0)) (W_nonneg v))
  rw [W_sq_sum, mul_pow, W_sq_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (L_nonneg _) (L_mul h (v i)) 2

theorem M_mul {a : ℝ} {f : R} (h : ∀ x, |eval x f| ≤ a) (A : Tensor R) :
    M (f • A) ≤ a * M A := by
  apply le_of_sq_le_sq _ (mul_nonneg ((abs_nonneg _).trans (h 0)) (M_nonneg A))
  rw [M_sq_sum, mul_pow, M_sq_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (W_nonneg _) (W_mul h (A i)) 2

#print axioms L_cs
#print axioms W_cs
#print axioms M_cs
#print axioms L_one
#print axioms L_mean
#print axioms L_add
#print axioms W_add
#print axioms M_add
#print axioms L_smul
#print axioms W_smul
#print axioms M_smul
#print axioms L_mono
#print axioms L_mul
#print axioms W_mul
#print axioms M_mul

end ADM.Quantum.Motion
