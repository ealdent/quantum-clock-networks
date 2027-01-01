import GowdyVolumeUVBase
import GowdyWeylAction

/-! # Conservation and uniqueness for the two-column system

The indefinite inner product is constant. The ordinary determinant
of two columns instead picks up an explicit scalar phase.
-/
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

def turn (w a b : ℝ) := phase (w * (Real.exp a - Real.exp b))

theorem turn_self (w a : ℝ) : turn w a a = 1 := by
  rw [turn,sub_self,mul_zero,Weyl.phase_zero]

theorem turn_comp (w a b c : ℝ) : turn w b c * turn w a b = turn w a c := by
  rw [turn,turn,turn,← Weyl.phase_add]
  congr 1
  ring

theorem turn_norm (w a b : ℝ) : ‖turn w a b‖ = 1 := Weyl.phase_norm _

theorem turn_deriv (w a b : ℝ) : HasDerivAt (turn w a)
    (-I * (w:ℂ) * (Real.exp b:ℂ) * turn w a b) b := by
  have hd := ((((Real.hasDerivAt_exp b).const_sub (Real.exp a)).const_mul w).ofReal_comp.mul_const I).cexp
  refine hd.congr_deriv ?_
  change turn w a b * _ = _
  push_cast
  ring

structure Evolves (w : ℝ) (u v : ℝ → ℂ) : Prop where
  du : ∀ b : ℝ, HasDerivAt u (v b / 2) b
  dv : ∀ b : ℝ, HasDerivAt v (u b / 2 - I * (w:ℂ) * (Real.exp b:ℂ) * v b) b

variable {w a : ℝ} {u v x y : ℝ → ℂ}

theorem Pair.evolves (p : Pair w a) : Evolves w p.u p.v := ⟨p.du,p.dv⟩

private theorem conj_deriv {f : ℝ → ℂ} {b : ℝ} {z : ℂ} (h : HasDerivAt f z b) :
    HasDerivAt (fun t => conj (f t)) (conj z) b :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

private theorem constant {f : ℝ → ℂ} (h : ∀ t, HasDerivAt f 0 t) (a b : ℝ) : f b = f a :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) b a

theorem Evolves.pairing (h : Evolves w u v) (k : Evolves w x y) (a b : ℝ) :
    conj (u b) * x b - conj (v b) * y b = conj (u a) * x a - conj (v a) * y a := by
  apply constant (f:=fun t => conj (u t) * x t - conj (v t) * y t) _ a b
  intro t
  refine (((conj_deriv (h.du t)).mul (k.du t)).sub
    ((conj_deriv (h.dv t)).mul (k.dv t))).congr_deriv ?_
  simp only [map_div₀,map_ofNat,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem Evolves.det (h : Evolves w u v) (a b : ℝ) :
    ‖u b‖^2 - ‖v b‖^2 = ‖u a‖^2 - ‖v a‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_pow] using h.pairing h a b

theorem Evolves.wedge (h : Evolves w u v) (k : Evolves w x y) (a b : ℝ) :
    u b * y b - v b * x b = turn w a b * (u a * y a - v a * x a) := by
  have ht (t : ℝ) : HasDerivAt (fun s => turn w s a)
      (I * (w:ℂ) * (Real.exp t:ℂ) * turn w t a) t := by
    have hd := ((((Real.hasDerivAt_exp t).sub_const (Real.exp a)).const_mul w).ofReal_comp.mul_const I).cexp
    refine hd.congr_deriv ?_
    change turn w t a * _ = _
    push_cast
    ring
  have he := constant (f:=fun t => turn w t a * (u t*y t - v t*x t)) (fun t =>
    ((ht t).mul (((h.du t).mul (k.dv t)).sub ((h.dv t).mul (k.du t)))).congr_deriv
      (by simp only [Pi.mul_apply,Pi.sub_apply]; ring)) a b
  rw [turn_self,one_mul] at he
  rw [← he,← mul_assoc,turn_comp,turn_self,one_mul]

theorem Evolves.mirror (h : Evolves w u v) (a : ℝ) :
    Evolves w (fun b => turn w a b * conj (v b)) (fun b => turn w a b * conj (u b)) := by
  constructor
  · intro b
    refine ((turn_deriv w a b).mul (conj_deriv (h.dv b))).congr_deriv ?_
    simp only [map_div₀,map_ofNat,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  · intro b
    refine ((turn_deriv w a b).mul (conj_deriv (h.du b))).congr_deriv ?_
    simp only [map_div₀,map_ofNat]
    ring

theorem Evolves.mix (h : Evolves w u v) (k : Evolves w x y) (r s : ℂ) :
    Evolves w (fun b => u b * r + x b * s) (fun b => v b * r + y b * s) := by
  constructor
  · intro b
    refine (((h.du b).mul_const r).add ((k.du b).mul_const s)).congr_deriv ?_
    ring
  · intro b
    refine (((h.dv b).mul_const r).add ((k.dv b).mul_const s)).congr_deriv ?_
    ring

theorem Pair.expand (p : Pair w a) (k : Evolves w x y) (b : ℝ) :
    x b = p.u b * x a + turn w a b * conj (p.v b) * y a ∧
    y b = p.v b * x a + turn w a b * conj (p.u b) * y a := by
  have h₁ := p.evolves.pairing k a b
  have h₂ := p.evolves.wedge k a b
  have h₃ := p.evolves.pairing p.evolves a b
  simp only [p.u_init,p.v_init,map_one,map_zero,one_mul,zero_mul,sub_zero] at h₁ h₂ h₃
  constructor
  · linear_combination p.u b * h₁ + conj (p.v b) * h₂ - x b * h₃
  · linear_combination p.v b * h₁ + conj (p.u b) * h₂ - y b * h₃

theorem Pair.unique (p q : Pair w a) : p = q := by
  have h (b : ℝ) : p.u b = q.u b ∧ p.v b = q.v b := by
    simpa only [q.u_init,q.v_init,mul_one,mul_zero,add_zero] using
      And.intro (p.expand q.evolves b).1.symm (p.expand q.evolves b).2.symm
  have hu : p.u = q.u := funext fun b => (h b).1
  have hv : p.v = q.v := funext fun b => (h b).2
  cases p
  cases q
  cases hu
  cases hv
  rfl

#print axioms turn
#print axioms turn_self
#print axioms turn_comp
#print axioms turn_norm
#print axioms turn_deriv
#print axioms Evolves
#print axioms Evolves.du
#print axioms Evolves.dv
#print axioms Pair.evolves
#print axioms Evolves.pairing
#print axioms Evolves.det
#print axioms Evolves.wedge
#print axioms Evolves.mirror
#print axioms Evolves.mix
#print axioms Pair.expand
#print axioms Pair.unique

end ADM.Gowdy.VolumeUV
