import GowdyVolumeSaturationComponent

/-! # Neither component can vanish throughout an interval

The first statement is unconditional. The second uses injectivity of
the factor almost everywhere in log area. -/
noncomputable section
namespace ADM.Gowdy.VolumeSaturation
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeMult VolumeLocal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

variable {x : Kin E} {a b : ℝ}

/-- A bounded linear observation that jointly detects each graph pair
cannot vanish throughout any open interval of a nonzero orbit. -/
theorem exists_observed (P : Data G →L[ℂ] Data G)
    (hr : ∀ X Y, Local G X Y → P X = 0 → P Y = 0 → X = 0)
    (hab : a < b) (hx : x ≠ 0) : ∃ t ∈ Ioo a b, P (frame G t x) ≠ 0 := by
  by_contra! h
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  have hzero (u : ℝ) (hu : u ∈ Ioo c b) : (∫ t in c..u, frame G t x) = 0 := by
    apply hr _ _ (integral_local G x c u)
    · rw [← P.intervalIntegral_comp_comm ((frame_cont G x).intervalIntegrable c u)]
      calc
        _ = ∫ _t in c..u, (0 : Data G) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hu.1.le] at ht
          exact h t ⟨hac.trans_le ht.1,ht.2.trans_lt hu.2⟩
        _ = 0 := by simp
    · rw [map_smul,map_sub,h u ⟨hac.trans hu.1,hu.2⟩,h c ⟨hac,hcb⟩,sub_self,smul_zero]
  have hd : HasDerivAt (fun s => ∫ t in c..s, frame G t x) 0 d := by
    refine (hasDerivAt_const d (0 : Data G)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hcd hdb] with u hu
    exact hzero u hu
  apply hx
  apply (frame G d).injective
  rw [map_zero]
  exact (integral_deriv G x c d).unique hd

theorem top_ne_zero_open (hab : a < b) (hx : x ≠ 0) :
    ∃ t ∈ Ioo a b, top G (frame G t x) ≠ 0 :=
  exists_observed G (top G) (fun _ _ => zero_of_top_zero G) hab hx

theorem top_ne_zero (hab : a < b) (hx : x ≠ 0) :
    ∃ t ∈ Icc a b, top G (frame G t x) ≠ 0 := by
  obtain ⟨t,ht,hn⟩ := top_ne_zero_open G hab hx
  exact ⟨t,Ioo_subset_Icc_self ht,hn⟩

variable (hinj : ∀ᵐ b : ℝ, Function.Injective (G.B b))

include hinj in
theorem top_ne_self_open (hab : a < b) (hx : x ≠ 0) :
    ∃ t ∈ Ioo a b, top G (frame G t x) ≠ frame G t x := by
  have he (X : Data G) : (top G - 1) X = 0 ↔ top G X = X := sub_eq_zero
  have hr (X Y : Data G) (hl : Local G X Y)
      (hX : (top G - 1) X = 0) (hY : (top G - 1) Y = 0) : X = 0 :=
    zero_of_top_self G hinj hl ((he X).mp hX) ((he Y).mp hY)
  obtain ⟨t,ht,hn⟩ := exists_observed G (top G - 1) hr hab hx
  exact ⟨t,ht,fun h => hn ((he _).mpr h)⟩

include hinj in
theorem top_ne_self (hab : a < b) (hx : x ≠ 0) :
    ∃ t ∈ Icc a b, top G (frame G t x) ≠ frame G t x := by
  obtain ⟨t,ht,hn⟩ := top_ne_self_open G hinj hab hx
  exact ⟨t,Ioo_subset_Icc_self ht,hn⟩

#print axioms exists_observed
#print axioms top_ne_zero_open
#print axioms top_ne_zero
#print axioms top_ne_self_open
#print axioms top_ne_self

end ADM.Gowdy.VolumeSaturation
