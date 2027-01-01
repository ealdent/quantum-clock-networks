import SplitAxialShell
import SplitThreeCurvWave

/-! Fixed smooth profiles with a nonvanishing transverse test on every fine grid. -/
noncomputable section
namespace ADM.Split.TransverseWave
open SplitLimit TorusSpace Finset SplitADM Repeat Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

def w : R := sn 1
def shape : R := algebraMap ℝ R (1/2) + cs 0
def c : R := (algebraMap ℝ R (1/2) + shape)^2

theorem shape_eval (x : Point) : eval x shape = 1/2 + Real.cos (x 0) := by
  rw [shape, map_add, cs_eval]
  rfl

theorem c_eq : c = (1 + cs 0)^2 := by
  have he : algebraMap ℝ R (1/2) + algebraMap ℝ R (1/2) = 1 := by
    rw [← map_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num, map_one]
  rw [c, shape, ← add_assoc, he]

theorem c_eval (x : Point) : eval x c = (1 + Real.cos (x 0))^2 := by
  rw [c_eq, map_pow, map_add, map_one, cs_eval]

theorem shape_axial (n : ℕ) : Dispersion.Axial (sample n shape) := by
  intro x y h
  simp [sample, shape_eval, node, offset, lift, h]

theorem c_axial (n : ℕ) : Dispersion.Axial (sample n c) := by
  intro x y h
  simp [sample, c_eval, node, offset, lift, h]

theorem w_axis (x y : Cell n) (h : x 1 = y 1) : sample n w x = sample n w y := by
  simp [sample, w, sn_eval, node, offset, lift, h]

theorem diff_w (n : ℕ) (i : I) :
    gridDiff n i r1 (sample n w) =
      if i = 1 then (Real.sin (mesh n) / mesh n) • sample n (cs 1) else 0 := by
  rw [← sample_center, show r1.h n = mesh n by simp [r1, Radius.fixed, Radius.h]]
  funext x
  by_cases hi : i = 1
  · subst i
    simp only [if_true, sample, SplitLimit.center, map_smul, map_sub, eval_translate, w,
      cs_eval, sn_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, mul_one,
      Real.sin_add, Real.cos_neg, Real.sin_neg]
    ring
  · simp [hi, sample, SplitLimit.center, eval_translate, w, axis]

theorem diff_w_zero (n : ℕ) : gridDiff n 0 r1 (sample n w) = 0 := by
  rw [diff_w, if_neg (by decide)]

theorem diff_w_two (n : ℕ) : gridDiff n 2 r1 (sample n w) = 0 := by
  rw [diff_w, if_neg (by decide)]

theorem witness_zero (hn : 20 ≤ n) :
    sample n c 0 ≠ SplitLimit.shift n (eight.steps n) (sample n c) 0 ∧
      gridDiff n 1 r1 (sample n w) 0 ≠ 0 := by
  have hn0 : node n 0 = 0 := by funext i; simp [node, offset, lift]
  constructor
  · change sample n c 0 ≠ sample n c (0 + rot n (eight.steps n))
    rw [← sample_translate]
    have hh : offset n (eight.steps n) 0 = 8 * mesh n := by
      simp [offset, eight, Near.fixed, mul_comm]
    have hlt : 8 * mesh n < Real.pi := by
      rw [mesh, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))]
      have h : (16:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (show 16 < n+1 by omega)
      nlinarith [mul_lt_mul_of_pos_left h Real.pi_pos]
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hlt.le
      (mul_pos (by norm_num) (mesh_pos n))
    rw [Real.cos_zero] at hc
    simp only [sample, eval_translate, hn0, zero_add, c_eval, Pi.zero_apply, Real.cos_zero, hh]
    apply ne_of_gt
    apply pow_lt_pow_left₀
    · linarith
    · linarith [Real.neg_one_le_cos (8 * mesh n)]
    · decide
  · rw [diff_w, if_pos rfl]
    simp only [Pi.smul_apply, smul_eq_mul, sample, hn0, cs_eval, Pi.zero_apply, Real.cos_zero,
      mul_one]
    exact (Three.sin_ratio_pos n hn).ne'

theorem witness (hn : 20 ≤ n) :
    ∃ x : Cell n, sample n c x ≠ SplitLimit.shift n (eight.steps n) (sample n c) x ∧
      gridDiff n 1 r1 (sample n w) x ≠ 0 := ⟨0, witness_zero hn⟩

#print axioms w
#print axioms shape
#print axioms c
#print axioms shape_eval
#print axioms c_eq
#print axioms c_eval
#print axioms shape_axial
#print axioms c_axial
#print axioms w_axis
#print axioms diff_w
#print axioms diff_w_zero
#print axioms diff_w_two
#print axioms witness_zero
#print axioms witness
end ADM.Split.TransverseWave
