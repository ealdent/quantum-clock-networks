import TorusGravitonHistoryJoint

/-! # A countably additive joint POVM on the group-averaged space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {n : ℕ} {E : Fin n → End} {K : End} {A : ℝ → End}
  {μ : Measure ℝ} {V : Set ℝ}
variable (D : Dynamics Hilbert)


theorem record_output (μ : Measure ℝ) (out : Fin n → ℝ) (E : Fin n → End)
    (V : Set ℝ) [DecidablePred (fun i => out i ∈ V)] :
    record D μ out E (univ ×ˢ V) =
      ∑ i ∈ Finset.univ.filter (fun i => out i ∈ V), averaged D μ (E i) := by
  rw [record,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : out i ∈ V
  · have e : (fun t : ℝ => (t,out i)) ⁻¹' (univ ×ˢ V) = univ := by ext; simp [hi]
    rw [if_pos hi,e,Measure.restrict_univ]
  · have e : (fun t : ℝ => (t,out i)) ⁻¹' (univ ×ˢ V) = ∅ := by ext; simp [hi]
    rw [if_neg hi,e,Measure.restrict_empty,averaged,integral_zero_measure]

/-- The scale marginal is entirely specified by the externally chosen sampling law. -/
theorem record_scale [IsFiniteMeasure μ] (hd : Regular D) (out : Fin n → ℝ)
    (he : Sample.IsPOVM E) (V : Set ℝ) :
    record D μ out E (V ×ˢ univ) = μ.real V • (1 : End) := by
  have h (i : Fin n) : (fun t : ℝ => (t,out i)) ⁻¹' (V ×ˢ univ) = V := by ext; simp
  have hi (k : Fin n) (_ : k ∈ Finset.univ) :
      Integrable (fun t => D.atReference t (E k)) (μ.restrict V) :=
    (integrable_const ‖E k‖).mono' (hd (E k)).aestronglyMeasurable
      (ae_of_all _ fun t => reference_bound D t (E k))
  simp only [record,h,averaged]
  rw [← integral_finset_sum Finset.univ hi]
  simp only [reference_total D _ he,setIntegral_const]

theorem record_additive [IsFiniteMeasure μ] (hd : Regular D)
    (out : Fin n → ℝ) (E : Fin n → End)
    (S : ℕ → Set (ℝ × ℝ)) (hs : ∀ j, MeasurableSet (S j))
    (hp : Pairwise (Function.onFun Disjoint S)) :
    HasSum (fun j => record D μ out E (S j)) (record D μ out E (⋃ j, S j)) := by
  let f (i : Fin n) (t : ℝ) := (t,out i)
  have hh (i : Fin n) (_ : i ∈ Finset.univ) :
      HasSum (fun j => averaged D (μ.restrict (f i ⁻¹' S j)) (E i))
        (averaged D (μ.restrict (f i ⁻¹' (⋃ j, S j))) (E i)) := by
    have hi : Integrable (fun t => D.atReference t (E i)) μ :=
      (integrable_const ‖E i‖).mono' (hd (E i)).aestronglyMeasurable
        (ae_of_all _ fun t => reference_bound D t (E i))
    have hm : Measurable (f i) := measurable_id.prodMk measurable_const
    rw [preimage_iUnion]
    refine hasSum_integral_iUnion (fun j => hm (hs j)) ?_ hi.integrableOn
    intro j k hjk
    exact Set.disjoint_left.mpr fun _ hj hk =>
      Set.disjoint_left.mp (hp hjk) hj hk
  exact hasSum_sum hh

def carry : End →+ (D.Reduced →L[ℂ] D.Reduced) where
  toFun := fun B => D.observable 0 B
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro z
    apply (D.read 0).injective
    rw [D.read_observable,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,map_zero]
  map_add' K L := by
    apply ContinuousLinearMap.ext
    intro z
    apply (D.read 0).injective
    rw [D.read_observable,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      map_add,D.read_observable,D.read_observable]

theorem carry_cont : Continuous (carry D) := by
  let R := (D.read 0).toLinearIsometry.toContinuousLinearMap
  let L := (D.read 0).symm.toLinearIsometry.toContinuousLinearMap
  change Continuous (fun B : End => L.comp (B.comp R))
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

structure JointPOVM (μ : Measure ℝ) (out : Fin n → ℝ) (E : Fin n → End) : Prop where
  sa : ∀ B, IsSelfAdjoint (D.observable 0 (record D μ out E B))
  pos : ∀ B (z : D.Reduced), 0 ≤ (⟪z,D.observable 0 (record D μ out E B) z⟫_ℂ).re
  normalized : D.observable 0 (record D μ out E univ) = 1
  countable : ∀ S : ℕ → Set (ℝ × ℝ), (∀ j, MeasurableSet (S j)) →
    Pairwise (Function.onFun Disjoint S) →
    HasSum (fun j => D.observable 0 (record D μ out E (S j)))
      (D.observable 0 (record D μ out E (⋃ j, S j)))
  commutes : ∀ B d x, D.lifted 0 (record D μ out E B) (D.W d x) =
    D.W d (D.lifted 0 (record D μ out E B) x)
  descends : ∀ B x, D.observable 0 (record D μ out E B) (D.classOf x) =
    D.classOf (D.applyTest 0 (record D μ out E B) x)

theorem joint_povm [IsProbabilityMeasure μ] (hd : Regular D) (out : Fin n → ℝ)
    (he : Sample.IsPOVM E) : JointPOVM D μ out E where
  sa B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    let K := record D μ out E B
    change ⟪D.observable 0 K x,y⟫_ℂ = ⟪x,D.observable 0 K y⟫_ℂ
    rw [← (D.read 0).inner_map_map,← (D.read 0).inner_map_map x,D.read_observable,
      D.read_observable]
    exact (record_sa D (μ:=μ) hd out he B).isSymmetric _ _
  pos B z := by
    rw [observable_inner]
    exact record_positive D hd out he B (D.read 0 z)
  normalized := by
    rw [record_total D hd out he]
    apply ContinuousLinearMap.ext
    intro x
    apply (D.read 0).injective
    rw [D.read_observable,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]
  countable S hs hp := (record_additive D (μ:=μ) hd out E S hs hp).map (carry D) (carry_cont D)
  commutes := joint_commutes D μ out E
  descends := joint_descends D μ out E

#print axioms record_output
#print axioms record_scale
#print axioms record_additive
#print axioms joint_povm

end ADM.Quantum.Osgood.Pair.History
