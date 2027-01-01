import GowdyVolumeCurrentContinuous

/-! # The dense linear domain of finite-band packets divisible by scale momentum -/
noncomputable section
namespace ADM.Gowdy.VolumeCurrent
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {x z w : Kin E} {R c : ℝ} {P C : E →L[ℂ] E}

variable {y u v : Kin E} {D : ℝ}

omit [InnerProductSpace ℂ E] in
theorem band_mono (h : R ≤ D) (hx : Band R x) : Band D x := by
  filter_upwards [hx] with k hk hs
  exact hk (fun h' => hs (Icc_subset_Icc (neg_le_neg h) h h'))

omit [InnerProductSpace ℂ E] in
theorem band_add (hx : Band R x) (hy : Band R y) : Band R (x + y) := by
  filter_upwards [hx, hy, Lp.coeFn_add x y] with k hk hl hm hs
  rw [hm,Pi.add_apply,hk hs,hl hs,add_zero]

theorem band_smul (s : ℂ) (hx : Band R x) : Band R (s • x) := by
  filter_upwards [hx,Lp.coeFn_smul s x] with k hk hl hs
  rw [hl,Pi.smul_apply,hk hs,smul_zero]

theorem times_add (hx : TimesK z x) (hy : TimesK w y) :
    TimesK (z+w) (x+y) := by
  filter_upwards [hx,hy,Lp.coeFn_add z w,Lp.coeFn_add x y] with k hk hl hm hn
  rw [hm,hn,Pi.add_apply,Pi.add_apply,smul_add,hk,hl]

theorem times_smul (s : ℂ) (hx : TimesK z x) : TimesK (s • z) (s • x) := by
  filter_upwards [hx,Lp.coeFn_smul s z,Lp.coeFn_smul s x] with k hk hm hn
  rw [hm,hn,Pi.smul_apply,Pi.smul_apply,smul_comm,hk]

theorem times_inj (h : TimesK z x) (h' : TimesK w x) : z = w := by
  apply Lp.ext
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  filter_upwards [hne,h,h'] with k hk hm hn
  exact smul_right_injective E (Complex.ofReal_ne_zero.mpr hk) (hm.trans hn.symm)

def core : Submodule ℂ (Kin E) where
  carrier := {x | ∃ z : Kin E, TimesK z x ∧ ∃ R : ℝ, 0 ≤ R ∧ Band R x ∧ Band R z}
  add_mem' := by
    rintro x y ⟨z,hx,R,hR,h₁,h₂⟩ ⟨w,hy,S,_,h₃,h₄⟩
    exact ⟨z+w,times_add hx hy,max R S,le_max_of_le_left hR,
      band_add (band_mono (le_max_left _ _) h₁) (band_mono (le_max_right _ _) h₃),
      band_add (band_mono (le_max_left _ _) h₂) (band_mono (le_max_right _ _) h₄)⟩
  zero_mem' := by
    have hz := Lp.coeFn_zero E 2 (volume : Measure ℝ)
    have hb : Band 0 (0 : Kin E) := by
      filter_upwards [hz] with k h _
      exact h
    refine ⟨0,?_,0,le_rfl,hb,hb⟩
    filter_upwards [hz] with k h
    rw [h,Pi.zero_apply,smul_zero]
  smul_mem' := by
    rintro s x ⟨z,hx,R,hR,h₁,h₂⟩
    exact ⟨s • z,times_smul s hx,R,hR,band_smul s h₁,band_smul s h₂⟩

theorem cut_times (R : ℝ) (h : TimesK z x) : TimesK (cut R z) (cut R x) := by
  filter_upwards [h,cut_ae R z,cut_ae R x] with k hk hl hm
  rw [hl,hm]
  by_cases he : k ∈ Icc (-R) R
  · rw [indicator_of_mem he,indicator_of_mem he,hk]
  rw [indicator_of_notMem he,indicator_of_notMem he,smul_zero]

theorem cut_tendsto (x : Kin E) : Tendsto (fun R : ℝ => cut R x) atTop (𝓝 x) := by
  refine VolumeShift.strong (fun R => cut_ae R x) ?_ ?_
  · intro R
    exact Eventually.of_forall fun k => norm_indicator_le_norm_self _ _
  apply Eventually.of_forall
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |k|] with R hR
  exact (indicator_of_mem (show k ∈ Icc (-R) R from abs_le.mp hR) _).symm

theorem core_dense : Dense (core (E := E) : Set (Kin E)) := by
  intro v
  refine closure_minimal ?_ isClosed_closure (VolumeShift.dense v)
  rintro x ⟨z,h⟩
  apply mem_closure_of_tendsto (cut_tendsto x)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact ⟨cut R z,cut_times R h,R,hR,cut_band _ _,cut_band _ _⟩

#print axioms band_mono
#print axioms band_add
#print axioms band_smul
#print axioms times_add
#print axioms times_smul
#print axioms times_inj
#print axioms core
#print axioms cut_times
#print axioms cut_tendsto
#print axioms core_dense

end ADM.Gowdy.VolumeCurrent
