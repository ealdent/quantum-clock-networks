import TorusAtlasAtomic

/-! # Uniform weighted ℓ¹ convergence of canonical rates on compact sets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeAtlas (site envelope_pos)

def weighted (y : Data) := ∑' i, envelope i * |y i|

structure Strong (K : Set State) (A : Finset Site → State → Data) (D : State → Data) : Prop where
  present : ∀ d ∈ K, Summable (fun i => envelope i * |D d i|)
  finite : ∀ S, ∀ d ∈ K, Summable (fun i => envelope i * |A S d i|)
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ S in atTop, ∀ d ∈ K, weighted (A S d - D d) < ε

theorem Strong.point {K : Set State} {A : Finset Site → State → Data} {D : State → Data}
    (h : Strong K A D) (hd : d ∈ K) :
    Tendsto (fun S => weighted (A S d - D d)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.limit ε hε] with S he
  have hn : 0 ≤ weighted (A S d - D d) :=
    tsum_nonneg fun i => mul_nonneg (envelope_pos i).le (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact he d hd

theorem strong_of_jets {K : Set State} {f : State → ℝ} (hf : Jets K cutoff f)
    (L : Coord →L[ℝ] State) (a : ℝ) {A : Finset Site → State → Data}
    (he : ∀ S, ∀ d ∈ K, ∀ i, A S d i = a * fderiv ℝ (f ∘ cutoff S) d (L (modeUnit i))) :
    Strong K A (fun d i => a * fderiv ℝ f d (L (modeUnit i))) := by
  refine ⟨fun d _ => (dual_bound (a • (fderiv ℝ f d).comp L)).1,?_,?_⟩
  · intro S d hd
    simp only [he S d hd]
    exact (dual_bound (a • (fderiv ℝ (f ∘ cutoff S) d).comp L)).1
  intro ε hε
  have hb : 0 < ‖a‖ * ‖L‖ + 1 := by positivity
  filter_upwards [hf.first _ (div_pos hε hb)] with S hS d hd
  let V := fderiv ℝ (f ∘ cutoff S) d - fderiv ℝ f d
  have hv : ‖V‖ < ε / (‖a‖ * ‖L‖ + 1) := lt_of_eq_of_lt
    (dist_eq_norm (fderiv ℝ (f ∘ cutoff S) d) (fderiv ℝ f d)).symm (hS d hd)
  have hlt : ‖a • V.comp L‖ < ε := by
    have he' : ‖a • V.comp L‖ ≤ ‖a‖ * (‖V‖ * ‖L‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      change ‖a * V (L x)‖ ≤ _
      rw [norm_mul,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _))) (norm_nonneg _)
    refine he'.trans_lt ?_
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hb).mp hv)
    nlinarith only [norm_nonneg V]
  have hh : A S d - (fun i => a * fderiv ℝ f d (L (modeUnit i))) =
      fun i => (a • V.comp L) (modeUnit i) := by
    funext i
    simp only [V,Pi.sub_apply,he S d hd,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,mul_sub]
  rw [hh]
  exact (dual_bound (a • V.comp L)).2.trans_lt hlt

#print axioms Strong.point
#print axioms strong_of_jets
end ADM.Quantum.TorusAtlas
