import HJMiniSource

/-!
# A mean-zero longitudinal momentum component

The chosen constant makes the correction have zero pairing with the
flat scale direction. The derivative supplies the spatial source.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 950000

def profile (k : ℕ) : R :=
  (1/2 : ℝ) • (mode k * mode k - (1/2 : ℝ) • (1 : R))

def responseTensor (k : ℕ) : Tensor R :=
  ![![profile k,0,0], ![0,0,0], ![0,0,0]]

def longitudinal (k : ℕ) : Fields J := pack (responseTensor k, 0)

theorem profile_zero (k : ℕ) (hk : 0 < k) : avg (profile k) = 0 := by
  rw [profile, map_smul, map_sub, map_smul, avg_one, mode_square_avg hk]
  simp

theorem longitudinal_projected (k : ℕ) :
    project region.flip (longitudinal k) = longitudinal k := by
  apply project_pack
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem longitudinal_centered (k : ℕ) (hk : 0 < k) :
    pairing (longitudinal k) background.val = 0 := by
  change pairing (pack (responseTensor k,0)) (pack (delta,0)) = 0
  rw [pairing_pack, Symbol.test, Symbol.contract, zero_mul, add_zero]
  change avg _ = 0
  simp [responseTensor, pair, Fin.sum_univ_three, delta, profile_zero k hk]

theorem longitudinal_mode (k : ℕ) (b d : ℝ) :
    pairing (longitudinal k) (polarizedMode k b d) = 0 := by
  rw [longitudinal, polarizedMode, pairing_pack, Symbol.test, Symbol.contract,
    zero_mul, add_zero, entries_mode]
  simp [responseTensor, pair, Fin.sum_univ_three]

theorem longitudinal_lie_mode (k : ℕ) (b d : ℝ) (X : Vec R) :
    pairing (longitudinal k) (liePacked X (polarizedMode k b d)) = 0 := by
  change pairing (pack (responseTensor k, 0))
    (pack (Symbol.dv chart X (polarization k b d, 0))) = _
  rw [pairing_pack, Symbol.test, Symbol.contract, Symbol.dv, zero_mul, add_zero, entries_mode]
  simp [responseTensor, pair, lie, Fin.sum_univ_three]

theorem longitudinal_lie_background (k : ℕ) (X : Vec R) :
    pairing (longitudinal k) ((tangent X).X background) =
      avg ((mode k * mode k) * chart.d 0 (X 0)) := by
  rw [tangent_X, longitudinal, pairing_pack, Symbol.test, Symbol.contract,
    Symbol.v, zero_mul, add_zero, background, flat_q]
  have h : pair (responseTensor k) (lie chart X delta) =
      2 * profile k * chart.d 0 (X 0) := by
    simp [responseTensor, pair, lie, Fin.sum_univ_three, delta]
    ring
  rw [h]
  change avg _ = _
  rw [profile, two_mul, ← add_smul, show (1/2:ℝ)+1/2 = 1 by norm_num,
    one_smul, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, stokes, smul_zero, sub_zero]

#print axioms profile_zero
#print axioms longitudinal_projected
#print axioms longitudinal_centered
#print axioms longitudinal_mode
#print axioms longitudinal_lie_mode
#print axioms longitudinal_lie_background

end ADM.Quantum.HJ.Mini
