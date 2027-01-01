import GowdyVolumeUVOdeTransport
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The transported field quadrature

Its two coefficients have equal norm. Their difference is the sum of the
components of the transported column (1,−1), whose initial derivative
separates them on both sides of the initial time for nonzero frequency.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open Complex (I)
open scoped ComplexConjugate Topology

def front (w a b : ℝ) : ℂ := (solve w a).u b + (solve w a).v b

def back (w a b : ℝ) : ℂ := turn w a b * conj (front w a b)

theorem transport_sum (w a b : ℝ) (z : ℂ × ℂ) :
    (transport w a b z).1 + (transport w a b z).2 =
      front w a b * z.1 + back w a b * z.2 := by
  simp only [transport, back, front, map_add]
  ring

theorem front_norm (w a b : ℝ) : ‖front w a b‖ = ‖back w a b‖ := by
  rw [back, norm_mul, turn_norm, one_mul, Complex.norm_conj]

theorem transverse_deriv (w a : ℝ) :
    HasDerivAt (fun b => front w a b - back w a b)
      (I * (w:ℂ) * (Real.exp a:ℂ)) a := by
  have he : (fun b => front w a b - back w a b) =
      fun b => (transport w a b (1,-1)).1 + (transport w a b (1,-1)).2 := by
    funext b
    simp [transport_sum, sub_eq_add_neg]
  rw [he]
  have ht := transport_evolves w a (1,-1)
  refine ((ht.du a).add (ht.dv a)).congr_deriv ?_
  simp only [transport_self]
  ring

theorem transverse {w : ℝ} (hw : w ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[≠] a, front w a b ≠ back w a b := by
  have hn : I * (w:ℂ) * (Real.exp a:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw))
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne')
  have hs := hasDerivAt_iff_tendsto_slope.mp (transverse_deriv w a)
  have h0 : front w a a - back w a a = 0 := by
    simp [back, front, turn_self, Pair.u_init, Pair.v_init]
  filter_upwards [hs.eventually_ne hn] with b hb
  intro he
  exact hb (by simp only [slope_def_module, he, h0, sub_self, smul_zero])

#print axioms front
#print axioms back
#print axioms transport_sum
#print axioms front_norm
#print axioms transverse_deriv
#print axioms transverse

end ADM.Gowdy.VolumeUV
