import HJPointwise

/-! # Polynomial majorants for the oscillatory sequence

The bounds use only positivity of the actual metric volume density.
The dominating waves are independent of frequency and may depend on
the prescribed lapse, interaction and polynomial.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def cap (a : R) := smearedVolume (a*a+1)

private theorem cap_bound (a b : R) (hb : ∀ x, |eval x b| ≤ 1) (z : Q) :
    ‖(region.calculus.value z (smearedVolume (a*b)) : ℂ)‖ ≤
      ‖(region.calculus.value z (cap a) : ℂ)‖ := by
  have hs (x : Point) := (sq_le_one_iff_abs_le_one _).mpr (hb x)
  have L := avg_pos (((a*a+1)+a*b) * (g z).v) (fun x => by
    rw [map_mul]
    refine mul_pos ?_ (g_positive z x)
    simp only [map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a + eval x b), sq_nonneg (eval x a)])
  have U := avg_pos (((a*a+1)-a*b) * (g z).v) (fun x => by
    rw [map_mul]
    refine mul_pos ?_ (g_positive z x)
    simp only [map_sub, map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a - eval x b), sq_nonneg (eval x a)])
  rw [add_mul, map_add] at L
  rw [sub_mul, map_sub] at U
  rw [cap, volume_value, volume_value, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (le_abs_self _)

private theorem tag_bound (a : R) (k : ℕ) (z : Q) :
    ‖(region.calculus.value z (tag a k) : ℂ)‖ ≤ ‖(region.calculus.value z (cap a) : ℂ)‖ :=
  cap_bound a (mode k) (fun x => by rw [mode_eval]; exact Real.abs_sin_le_one _) z

def probeCap (a : R) (p : Wave) : Wave := mult (cap a) (mult (cap 1) p)

theorem probe_bound (a : R) (p : Wave) (k : ℕ) (z : Q) :
    ‖(probe a p k).val z‖ ≤ ‖(probeCap a p).val z‖ := by
  simp only [probe, probeCap, mult_apply, norm_mul]
  exact mul_le_mul (tag_bound a k z)
    (mul_le_mul_of_nonneg_right (tag_bound 1 k z) (norm_nonneg _))
      (by positivity) (norm_nonneg _)

private theorem K_pair (N a : R) (k : ℕ) (z : Q) :
    (gravK N (probe a seed k)).val z =
      (3/4 : ℂ) * (region.calculus.value z (smearedVolume
        ((N*a)*(mode k * mode k))) : ℂ) := by
  have e := gravK_mul_atom N (tag a k) (tag 1 k)
  rw [br_apply, gravK_atom, map_zero, sub_zero] at e
  rw [probe, mult_seed, e, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    atom_apply, tag, tag, normal, gamma_volume,
    show N * (a * mode k) * (1 * mode k) = N*a * (mode k * mode k) by ring,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_ofNat]
  ring

def kineticCap (N a : R) : Wave := (3/4 : ℂ) • atom (cap (N*a))

theorem H_bound (u : Interaction) (Λ : ℝ) (N a : R) (k : ℕ) (z : Q) :
    ‖(H u Λ N (probe a seed k)).val z‖ ≤
      ‖(kineticCap N a).val z‖ + ‖(mult (normal u Λ N).U (probeCap a seed)).val z‖ := by
  rw [H_base, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [K_pair, kineticCap, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      atom_apply, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (cap_bound _ _ ?_ _) (norm_nonneg _)
    intro x
    rw [map_mul, mode_eval, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [mult_apply, mult_apply, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (probe_bound a seed k z) (norm_nonneg _)

#print axioms probe_bound
#print axioms H_bound
end ADM.Quantum.HJ.Oscillation
