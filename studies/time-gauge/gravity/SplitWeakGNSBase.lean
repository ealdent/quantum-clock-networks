import SplitGNS

/-! # Asymptotic orthogonality of a moving lapse to all fixed lapses -/

noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance V)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {ι : Type*} {l : Filter ι} {u w : ι → R} {v r : ℝ}

/-- The variance increments seen by translating any fixed lapse. -/
def WeakVariance (l : Filter ι) (u : ι → R) (v : ℝ) : Prop :=
  ∀ g : R, Tendsto (fun i => variance (u i + g)) l (𝓝 (v + variance g))

private theorem variance_sum (f g : R) :
    variance (f+g) = variance f + variance g + 2 * V * avg (f*g) := by
  simp only [variance,mul_add,add_mul,map_add,mul_comm g f]
  ring

/-- V is strictly positive, so one may test with the unscaled spatial integral. -/
theorem weakVariance_iff :
    WeakVariance l u v ↔ Tendsto (fun i => variance (u i)) l (𝓝 v) ∧
      ∀ g : R, Tendsto (fun i => avg (u i * g)) l (𝓝 0) := by
  constructor
  · intro h
    have hu : Tendsto (fun i => variance (u i)) l (𝓝 v) := by
      simpa [variance] using h 0
    refine ⟨hu,fun g => ?_⟩
    have hv := ((h g).sub (hu.add_const (variance g))).div_const (2*V)
    rw [sub_self,zero_div] at hv
    refine hv.congr' (Eventually.of_forall fun i => ?_)
    rw [variance_sum,add_sub_cancel_left,mul_div_cancel_left₀]
    exact (mul_pos (by norm_num) Moment.V_pos).ne'
  · rintro ⟨hu,hg⟩ g
    simpa only [variance_sum,mul_zero,add_zero] using
      (hu.add_const (variance g)).add ((hg g).const_mul (2*V))

theorem WeakVariance.variance_limit (hu : WeakVariance l u v) :
    Tendsto (fun i => variance (u i)) l (𝓝 v) := (weakVariance_iff.mp hu).1

theorem WeakVariance.orthogonal (hu : WeakVariance l u v) (g : R) :
    Tendsto (fun i => avg (u i * g)) l (𝓝 0) := (weakVariance_iff.mp hu).2 g

theorem WeakVariance.on_copies (hu : WeakVariance l u v) (f g : R) (x y : Space) :
    Tendsto (fun i => ⟪η f x,T (u i) (η g y)⟫_ℂ) l
      (𝓝 ((Real.exp (-v / 2):ℂ) * ⟪η f x,η g y⟫_ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp ((hu (g-f)).neg.div_const 2).rexp
  rw [show -(v + variance (g-f)) / 2 = -v/2 + -variance (g-f)/2 by ring,Real.exp_add] at h
  simpa only [Function.comp_def,T_η,inner_η,add_sub_assoc,Complex.ofReal_mul,mul_assoc] using
    h.mul_const ⟪x,y⟫_ℂ

theorem WeakVariance.on_packs (hu : WeakVariance l u v) (a b : Family) :
    Tendsto (fun i => ⟪pack a,T (u i) (pack b)⟫_ℂ) l
      (𝓝 ((Real.exp (-v / 2):ℂ) * ⟪pack a,pack b⟫_ℂ)) := by
  simp only [pack_sum,map_sum,sum_inner,inner_sum,Finset.mul_sum]
  exact tendsto_finset_sum _ fun g _ => tendsto_finset_sum _ fun f _ =>
    hu.on_copies f g (a f) (b g)

#print axioms WeakVariance
#print axioms weakVariance_iff
#print axioms WeakVariance.variance_limit
#print axioms WeakVariance.orthogonal
#print axioms WeakVariance.on_copies
#print axioms WeakVariance.on_packs

end ADM.Split.Finite.GNS
