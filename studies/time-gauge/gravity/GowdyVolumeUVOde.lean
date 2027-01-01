import GowdyVolumeUVOdeTransport

/-! # Finite-time composition, reversal and sign of the frequency -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem solve_comp_u (w a b c : ℝ) :
    (solve w a).u c = (solve w b).u c * (solve w a).u b +
      turn w b c * conj ((solve w b).v c) * (solve w a).v b :=
  ((solve w b).expand (solve w a).evolves c).1

theorem solve_comp_v (w a b c : ℝ) :
    (solve w a).v c = (solve w b).v c * (solve w a).u b +
      turn w b c * conj ((solve w b).u c) * (solve w a).v b :=
  ((solve w b).expand (solve w a).evolves c).2

theorem solve_reverse_u (w a b : ℝ) :
    (solve w b).u a = conj ((solve w a).u b) := by
  simpa only [Pair.u_init,Pair.v_init,map_one,map_zero,mul_one,mul_zero,one_mul,zero_mul,
    sub_zero] using (solve w a).evolves.pairing (solve w b).evolves b a

theorem solve_reverse_v (w a b : ℝ) :
    (solve w b).v a = -turn w b a * (solve w a).v b := by
  simpa only [Pair.u_init,Pair.v_init,mul_one,mul_zero,one_mul,zero_mul,
    sub_zero,zero_sub,mul_neg,neg_mul] using (solve w a).evolves.wedge (solve w b).evolves b a

theorem solve_neg (w a b : ℝ) :
    (solve (-w) a).u b = conj ((solve w a).u b) ∧
    (solve (-w) a).v b = conj ((solve w a).v b) := by
  let p := solve w a
  have hd : Evolves (-w) (fun t => conj (p.u t)) (fun t => conj (p.v t)) := by
    constructor
    · intro t
      have h : HasDerivAt (fun b => conj (p.u b)) (conj (p.v t / 2)) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (p.du t)
      simpa only [map_div₀,map_ofNat] using h
    · intro t
      have h : HasDerivAt (fun b => conj (p.v b))
          (conj (p.u t / 2 - I * (w:ℂ) * (Real.exp t:ℂ) * p.v t)) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (p.dv t)
      refine h.congr_deriv ?_
      simp only [map_div₀,map_ofNat,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,
        Complex.ofReal_neg]
      ring
  have he := (solve (-w) a).expand hd b
  simp only [p.u_init,p.v_init,map_one,map_zero,mul_one,mul_zero,add_zero] at he
  exact ⟨he.1.symm,he.2.symm⟩

#print axioms solve_comp_u
#print axioms solve_comp_v
#print axioms solve_reverse_u
#print axioms solve_reverse_v
#print axioms solve_neg
end ADM.Gowdy.VolumeUV
