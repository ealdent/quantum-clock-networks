import DensityCovBase

/-! # Algebraic Ward identities

Two test functions on a single circle suffice whenever the weight is
nonzero. At weight zero an independent second circle supplies the two
additional tests. No Fourier expansion or limiting argument is involved.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

variable {w : ℝ} {B : Form}

theorem rho_const (w : ℝ) (i : Fin 3) (f : R) : ρ w i 1 f = chart.d i f := by
  rw [ρ,Derivation.map_one_eq_zero,one_mul,zero_mul,smul_zero,add_zero]

theorem rho_unit (w : ℝ) (i : Fin 3) (h : R) : ρ w i h 1 = w • chart.d i h := by
  rw [ρ,Derivation.map_one_eq_zero,mul_zero,zero_add,mul_one]

theorem rho_full (i : Fin 3) (h f : R) : ρ 1 i h f = chart.d i (h*f) := by
  rw [ρ,one_smul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (chart.d i h)]

theorem rho_pair (w : ℝ) (i : Fin 3) (f : R) :
    ρ w i (f*cs i) (sn i) - ρ w i (f*sn i) (cs i) = (1-w) • f := by
  apply eval_ext
  intro x
  have e := congrArg (eval x) (circle i)
  rw [map_add,map_pow,map_pow,map_one] at e
  simp only [ρ,Derivation.leibniz,d_sn,d_cs,ite_true,smul_eq_mul,map_sub,map_neg,
    map_add,map_smul,map_mul]
  linear_combination (1-w)*eval x f*e

theorem rho_cross (w : ℝ) (i : Fin 3) (f g : R) :
    sn i * ρ w i (f*cs i) g - cs i * ρ w i (f*sn i) g = (-w) • (f*g) := by
  apply eval_ext
  intro x
  have e := congrArg (eval x) (circle i)
  rw [map_add,map_pow,map_pow,map_one] at e
  simp only [ρ,Derivation.leibniz,d_sn,d_cs,ite_true,smul_eq_mul,map_sub,map_neg,
    map_add,map_smul,map_mul]
  linear_combination -w*eval x f*eval x g*e

namespace Ward

theorem flip (H : Ward w B) : Ward w B.flip := by
  intro i h f g
  exact (add_comm _ _).trans (H i h g f)

theorem unit_deriv (H : Ward w B) (i : Fin 3) (f : R) : B 1 (chart.d i f) = 0 := by
  have e := H i 1 1 f
  rwa [rho_const,rho_const,Derivation.map_one_eq_zero,map_zero,LinearMap.zero_apply,
    zero_add] at e

theorem derivative (H : Ward w B) (i : Fin 3) (h f : R) :
    w * B (chart.d i h) f = (1-w) * B 1 (chart.d i h * f) := by
  have e := H i h 1 f
  rw [rho_unit,map_smul,LinearMap.smul_apply,smul_eq_mul,ρ,map_add,map_smul,smul_eq_mul] at e
  have u := H.unit_deriv i (h*f)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,map_add] at u
  linear_combination e - u

theorem pair_test (H : Ward w B) (i : Fin 3) (f g : R) :
    (1-w)*B f g + (B (sn i) (ρ w i (f*cs i) g) - B (cs i) (ρ w i (f*sn i) g)) = 0 := by
  have e := congrArg (fun a => B a g) (rho_pair w i f)
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
  linear_combination H i (f*cs i) (sn i) g - H i (f*sn i) (cs i) g - e

theorem factor (H : Ward w B) (f g : R) :
    w*(1-w)*(B f g - B 1 (f*g)) = 0 := by
  let i : Fin 3 := 0
  have hs := H.derivative i (-cs i) (ρ w i (f*cs i) g)
  rw [map_neg,d_cs,if_pos rfl,neg_neg] at hs
  have hc := H.derivative i (sn i) (ρ w i (f*sn i) g)
  rw [d_sn,if_pos rfl] at hc
  have e := congrArg (B 1) (rho_cross w i f g)
  rw [map_sub,map_smul,smul_eq_mul] at e
  linear_combination w * H.pair_test i f g - hs + hc - (1-w)*e

theorem product (H : Ward w B) (hz : w ≠ 0) (ho : w ≠ 1) (f g : R) :
    B f g = B 1 (f*g) :=
  sub_eq_zero.mp ((mul_eq_zero.mp (H.factor f g)).resolve_left
    (mul_ne_zero hz (sub_ne_zero.mpr ho.symm)))

private theorem independent (H : Ward 0 B) (i : Fin 3) (f g : R)
    (hg : chart.d i g = 0) : B f g = 0 := by
  have hz (k : R) : ρ 0 i k g = 0 := by rw [ρ,hg,mul_zero,zero_smul,zero_add]
  have h := H.pair_test i f g
  rwa [sub_zero,one_mul,hz,hz,map_zero,map_zero,sub_zero,add_zero] at h

/-- Weight zero needs no division by w. The second coordinate is
constant along the first pair of trigonometric probes. -/
theorem scalar (H : Ward 0 B) (f g : R) : B f g = 0 := by
  have hs (t : R) : B (sn 0) t = 0 :=
    H.flip.independent 1 t (sn 0) (by rw [d_sn,if_neg (by decide)])
  have hc (t : R) : B (cs 0) t = 0 :=
    H.flip.independent 1 t (cs 0) (by rw [d_cs,if_neg (by decide)])
  have h := H.pair_test 0 f g
  rwa [sub_zero,one_mul,hs,hc,sub_zero,add_zero] at h

theorem zero (H : Ward w B) (hhalf : w ≠ 1/2) (hone : w ≠ 1) (f g : R) :
    B f g = 0 := by
  by_cases hz : w = 0
  · subst w
    exact H.scalar f g
  have e (k u : R) : B 1 (chart.d 0 k * u) = 0 := by
    have d := H.derivative 0 k u
    rw [H.product hz hone] at d
    apply (mul_eq_zero.mp (show (2*w-1)*B 1 (chart.d 0 k * u) = 0 by
      linear_combination d)).resolve_left
    intro he
    apply hhalf
    linarith
  have a := e (sn 0) (cs 0 * (f*g))
  have b := e (-cs 0) (sn 0 * (f*g))
  rw [d_sn,if_pos rfl] at a
  rw [map_neg,d_cs,if_pos rfl,neg_neg] at b
  have split : cs 0 * (cs 0 * (f*g)) + sn 0 * (sn 0 * (f*g)) = f*g := by
    rw [← mul_assoc (cs 0) (cs 0),← mul_assoc (sn 0) (sn 0),← pow_two,← pow_two,
      ← add_mul,add_comm,circle,one_mul]
  rw [H.product hz hone,← split,map_add,a,b,zero_add]

end Ward

#print axioms rho_pair
#print axioms rho_cross
#print axioms Ward.unit_deriv
#print axioms Ward.derivative
#print axioms Ward.factor
#print axioms Ward.product
#print axioms Ward.scalar
#print axioms Ward.zero
end ADM.Quantum.DensityCov
