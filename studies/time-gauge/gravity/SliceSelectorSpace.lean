import SliceSelectorBase
import Mathlib.MeasureTheory.Function.L2Space

/-! # Translation on the vector valued torus and its entire fixed space -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000

attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


abbrev H (E : Type) [NormedAddCommGroup E] := Lp E 2 haar

variable (E) in
def J : E →ₗᵢ[ℂ] H E where
  toLinearMap := Lp.constₗ 2 haar ℂ
  norm_map' v := by
    change ‖Lp.const 2 haar v‖ = ‖v‖
    rw [Lp.norm_const _ _ _ (by norm_num),Measure.real,measure_univ,ENNReal.toReal_one,Real.one_rpow,mul_one]

theorem J_ae (v : E) : ⇑(J E v) =ᵐ[haar] fun _ => v := Lp.coeFn_const 2 haar v

variable (E) in
def T (d : X) : H E →ₗᵢ[ℂ] H E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub_right haar (loc d))

theorem T_ae (d : X) (v : H E) : ⇑(T E d v) =ᵐ[haar] fun z => v (z-loc d) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_sub_right haar (loc d))

theorem T_zero (v : H E) : T E 0 v = v := by
  apply Lp.ext
  simpa only [loc_zero,sub_zero] using T_ae 0 v

theorem T_add (d e : X) (v : H E) : T E (d+e) v = T E d (T E e v) := by
  apply Lp.ext
  filter_upwards [T_ae (d+e) v,T_ae d (T E e v),
    (measurePreserving_sub_right haar (loc d)).quasiMeasurePreserving.ae (T_ae e v)]
    with z h₁ h₂ h₃
  simpa only [h₁,h₂,loc_add,sub_sub] using h₃.symm

theorem T_continuous (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Continuous (fun p : X × H E => T E p.1 p.2) := by
  let f (p : X × H E) : C(Tor,Tor) := ⟨fun z => z - loc p.1,continuous_id.sub continuous_const⟩
  have h : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub (loc_continuous.comp (continuous_fst.comp continuous_fst))
  exact continuous_snd.compMeasurePreservingLp h
    (fun p => measurePreserving_sub_right haar (loc p.1)) (by norm_num)

theorem stable (d : X) (v : E) : T E d (J E v) = J E v := by
  apply Lp.ext
  filter_upwards [T_ae d (J E v),J_ae v,
    (measurePreserving_sub_right haar (loc d)).quasiMeasurePreserving.ae (J_ae v)] with z ha hb hc
  exact ha.trans (hc.trans hb.symm)

theorem fixed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Reduction.Fixed (J E) (T E) where
  stable := stable
  full v hv := by
    have h (d : Tor) : ∀ᵐ z ∂haar, v (z+d) = v z := by
      obtain ⟨e,he⟩ := loc_onto (-d)
      have h' := (T_ae e v).symm
      rw [hv,he] at h'
      simpa only [sub_neg_eq_add] using h'
    have hm : MeasurableSet {p : Tor × Tor | v (p.2+p.1) = v p.2} :=
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_snd.add measurable_fst)).measurableSet_eq_fun
        ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
    obtain ⟨z,hz⟩ := ((Measure.ae_ae_comm (μ:=haar) (ν:=haar)
      (p := fun d z => v (z+d) = v z) hm).mp (Filter.Eventually.of_forall h)).exists
    refine ⟨v z,Lp.ext ?_⟩
    filter_upwards [J_ae (v z),(measurePreserving_sub_right haar z).quasiMeasurePreserving.ae hz]
      with a ha hb
    simpa only [ha,add_sub_cancel] using hb.symm

#print axioms T_continuous
#print axioms T_add
#print axioms fixed
end ADM.Slice.Selector
