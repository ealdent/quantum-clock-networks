import SplitWeakGNSBase

/-! # Weak translation limits on the full Gaussian space -/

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

private theorem dense_tendsto (A : ι → K → ℂ) (B : K → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ i a b, dist (A i a) (A i b) ≤ C * dist a b) (hB : Continuous B)
    (h : ∀ a : Family, Tendsto (fun i => A i (pack a)) l (𝓝 (B (pack a)))) (x : K) :
    Tendsto (fun i => A i x) l (𝓝 (B x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (hB.continuousAt (x:=x)) _ he
  have hc : 0 < C + 1 := by positivity
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp pack_dense x _
    (lt_min hδ (div_pos he hc))
  have hd := hb (show dist (pack a) x < δ by rw [dist_comm]; exact (lt_min_iff.mp ha).1)
  have hm := (lt_div_iff₀ hc).mp (lt_min_iff.mp ha).2
  filter_upwards [Metric.tendsto_nhds.mp (h a) _ he] with i hi
  refine (dist_triangle4 _ (A i (pack a)) (B (pack a)) _).trans_lt ?_
  have hn := hA i x (pack a)
  nlinarith [show 0 ≤ dist x (pack a) from dist_nonneg]

/-- Arbitrary fixed vectors detect a scalar weak operator limit. -/
theorem WeakVariance.weak (hu : WeakVariance l u v) (x y : K) :
    Tendsto (fun i => ⟪x,T (u i) y⟫_ℂ) l
      (𝓝 ((Real.exp (-v / 2):ℂ) * ⟪x,y⟫_ℂ)) := by
  refine dense_tendsto (fun i z => ⟪z,T (u i) y⟫_ℂ)
    (fun z => (Real.exp (-v / 2):ℂ) * ⟪z,y⟫_ℂ) ‖y‖ (norm_nonneg _) ?_ (by fun_prop) ?_ x
  · intro i a b
    rw [dist_eq_norm,←inner_sub_left,dist_eq_norm,mul_comm]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  intro a
  refine dense_tendsto (fun i z => ⟪pack a,T (u i) z⟫_ℂ)
    (fun z => (Real.exp (-v / 2):ℂ) * ⟪pack a,z⟫_ℂ) ‖pack a‖ (norm_nonneg _) ?_
    (by fun_prop) (hu.on_packs a) y
  intro i b c
  rw [dist_eq_norm,←inner_sub_right,←map_sub,dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem reference_unit : ⟪embed 1,embed 1⟫_ℂ = 1 := by
  rw [realizes.inner,SplitWick.Grid.gram_unit,MvPolynomial.coeff_zero_one]

theorem weak_iff :
    (∀ x y : K, Tendsto (fun i => ⟪x,T (u i) y⟫_ℂ) l
      (𝓝 ((Real.exp (-v / 2):ℂ) * ⟪x,y⟫_ℂ))) ↔ WeakVariance l u v := by
  refine ⟨?_,fun hu => hu.weak⟩
  intro h g
  have he := h (η 0 (embed 1)) (η g (embed 1))
  simp only [T_η,inner_η,sub_zero,reference_unit,mul_one,←Complex.ofReal_mul,
    ←Real.exp_add] at he
  have ht := (Complex.continuous_re.tendsto _).comp he
  simp only [Function.comp_def,Complex.ofReal_re] at ht
  have hv := (ht.log (Real.exp_pos _).ne').mul_const (-2)
  rw [Real.log_exp,show (-v/2 + -variance g/2) * -2 = v + variance g by ring] at hv
  refine hv.congr' (Eventually.of_forall fun i => ?_)
  rw [Real.log_exp]
  ring

#print axioms WeakVariance.weak
#print axioms reference_unit
#print axioms weak_iff

end ADM.Split.Finite.GNS
