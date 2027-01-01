import EinsteinVertexPolarization
import LatticeTTProject

/-! # Continuity of the transverse traceless projector in scaled lattice directions

The rescaling need not converge itself. Only the scaled vector must approach
a nonzero direction. This avoids choosing a continuous polarization basis.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000

/-- Convergence of the three rescaled components of a lattice vector. -/
def Direction {α : Type} (l : Filter α) (s : α → ℝ) (p : α → LatticeTT.Lattice)
    (u : LatticeTT.Lattice) : Prop :=
  ∀ i, Tendsto (fun a => s a * (p a i : ℝ)) l (𝓝 (u i : ℝ))

variable {α : Type} {l : Filter α} {s : α → ℝ}
  {p q r : α → LatticeTT.Lattice} {u v w : LatticeTT.Lattice}
  {A B C : Tensor ℝ}

theorem Direction.neg_add (hp : Direction l s p u) (hq : Direction l s q v)
    (h : u + v + w = 0) : Direction l s (fun a => -(p a + q a)) w := by
  intro i
  have e : u i + v i + w i = 0 := congrFun h i
  have e' : -((u i:ℝ)+(v i:ℝ)) = (w i:ℝ) := by
    exact_mod_cast (show -(u i + v i) = w i by omega)
  simpa only [Pi.neg_apply,Pi.add_apply,Int.cast_neg,Int.cast_add,mul_neg,mul_add,e'] using
    ((hp i).add (hq i)).neg

theorem Direction.square (hp : Direction l s p u) :
    Tendsto (fun a => s a ^ 2 * freqSq (p a)) l (𝓝 (freqSq u)) := by
  simp only [freqSq,Finset.mul_sum,← mul_pow]
  exact tendsto_finset_sum _ (fun i _ => (hp i).pow 2)

theorem Direction.frequency (hp : Direction l s p u) (hs : ∀ a, 0 < s a) :
    Tendsto (fun a => s a * freq (p a)) l (𝓝 (freq u)) := by
  refine hp.square.sqrt.congr (fun a => ?_)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hs a).le,freq]

theorem Direction.rad (hp : Direction l s p u) (A : Tensor ℝ) (i : I) :
    Tendsto (fun a => s a * radial (p a) A i) l (𝓝 (radial u A i)) := by
  simp only [radial,Finset.mul_sum,← mul_assoc]
  exact tendsto_finset_sum _ (fun j _ => (hp j).mul_const _)

theorem Direction.axis (hp : Direction l s p u) (hs : ∀ a, 0 < s a)
    (hu : u ≠ 0) (A : Tensor ℝ) :
    Tendsto (fun a => axial (p a) A) l (𝓝 (axial u A)) := by
  have hm : Tendsto (fun a => s a ^ 2 * moment (p a) (radial (p a) A)) l
      (𝓝 (moment u (radial u A))) := by
    simp only [moment,Finset.mul_sum]
    refine tendsto_finset_sum _ (fun i _ => ((hp i).mul (hp.rad A i)).congr fun a => ?_)
    ring
  refine (hm.div hp.square (freqSq_pos hu).ne').congr fun a => ?_
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (hs a).ne')

theorem Direction.projected_limit (hp : Direction l s p u) (hs : ∀ a, 0 < s a)
    (hu : u ≠ 0) (ha : TT u A) :
    Tendsto (fun a => projectTT (p a) A) l (𝓝 A) := by
  have ax := hp.axis hs hu A
  have tr : Tendsto (fun a => tracePart (p a) A) l (𝓝 (tracePart u A)) :=
    (tendsto_const_nhds.sub ax).div_const 2
  have ds (i : I) : Tendsto (fun a => shiftPart (p a) A i / s a) l
      (𝓝 (shiftPart u A i)) := by
    have h := ((hp.rad A i).sub (((ax.add tr).div_const 2).mul (hp i))).div hp.square
      (freqSq_pos hu).ne'
    refine h.congr (fun a => ?_)
    simp only [Pi.div_apply,shiftPart]
    rw [show s a * radial (p a) A i - (axial (p a) A + tracePart (p a) A) / 2 *
        (s a * ((p a i):ℝ)) = s a * (radial (p a) A i -
        (axial (p a) A + tracePart (p a) A) / 2 * ((p a i):ℝ)) by ring,
      pow_two,mul_assoc,mul_div_mul_left _ _ (hs a).ne',mul_comm (s a),div_mul_eq_div_div]
  have dt : Tendsto (fun a => projectTT (p a) A) l (𝓝 (projectTT u A)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h₁ : Tendsto (fun a => (p a i:ℝ) * shiftPart (p a) A j) l
        (𝓝 ((u i:ℝ) * shiftPart u A j)) := by
      refine ((hp i).mul (ds j)).congr (fun a => ?_)
      rw [mul_comm (s a),mul_assoc,mul_div_cancel₀ _ (hs a).ne']
    have h₂ : Tendsto (fun a => shiftPart (p a) A i * (p a j:ℝ)) l
        (𝓝 (shiftPart u A i * (u j:ℝ))) := by
      refine ((ds i).mul (hp j)).congr (fun a => ?_)
      rw [← mul_assoc,div_mul_cancel₀ _ (hs a).ne']
    exact tendsto_const_nhds.sub ((h₁.add h₂).add (tr.mul_const _))
  rwa [LatticeTT.fixed ha] at dt

#print axioms Direction.projected_limit

end ADM.Quantum.HJ.TensorCubic.Shell
