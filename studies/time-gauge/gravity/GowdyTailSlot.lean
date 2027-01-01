import GowdyPhysicalLaw

/-! # A remote one-site event on the paired oscillator sector

Beyond the support of a finite tensor word the position projection
simply inserts a masked vacuum in the chosen slot. -/
noncomputable section
namespace ADM.Gowdy.Position₂
open MeasureTheory Set Filter Product Weyl
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

variable {B : Set (ℝ × ℝ)}

def siteEvent (i : ℕ) (hb : MeasurableSet B) : Space h →L[ℂ] Space h :=
  project ((measurable_pi_apply i) hb)

theorem mask_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
    (ha : MeasurableSet A) (v : Lp ℂ 2 μ) : ‖Position.mask ha v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Position.mask_ae ha v] with w hw
  rw [hw]
  by_cases hm : w ∈ A <;> simp [hm]

theorem siteEvent_bound (i : ℕ) (hb : MeasurableSet B) (x : Space h) :
    ‖siteEvent i hb x‖ ≤ ‖x‖ := by
  rw [← observe.norm_map (siteEvent i hb x),siteEvent,observe_project]
  exact (mask_bound _ _).trans_eq (observe.norm_map _)

theorem inserted (i : ℕ) (hb : MeasurableSet B) (f : Word h) (hi : level f ≤ i) :
    siteEvent i hb (ket f) = ket (fill f i (Position.mask hb vacuum₂)) := by
  apply observe.injective
  apply Lp.ext
  let v := Position.mask hb vacuum₂
  let J := Finset.range i
  have hf : ∀ j ∉ J, f.val j = vacuum₂ :=
    fun j hj => after_level f j (hi.trans (Nat.le_of_not_lt (fun hh => hj (Finset.mem_range.mpr hh))))
  have hg : ∀ j ∉ insert i J, (fill f i v).val j = vacuum₂ := by
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    simp only [fill,if_neg hj.1,hf j hj.2]
  have hm : ∀ᵐ z ∂base, v (z i) = B.indicator (⇑vacuum₂) (z i) :=
    paired.coordinate_ae i (paired.vacuum_ac.ae_le (Position.mask_ae hb vacuum₂))
  have hn : ∀ᵐ z ∂base, vacuum₂ (z i) ≠ 0 :=
    paired.coordinate_ae i (paired.vacuum_ac.ae_le vacuum₂_ne)
  have hnJ : i ∉ J := by simp [J]
  rw [siteEvent]
  filter_upwards [project_ae ((measurable_pi_apply i) hb) (ket f),observe_ket_ae f J hf,
    observe_ket_ae (fill f i v) (insert i J) hg,hm,hn] with z hz hf' hg' hv hn'
  have hm' : (fill f i v).val i = v := by simp [fill]
  have hp : ∏ j ∈ J, (fill f i v).val j (z j) / vacuum₂ (z j) =
      ∏ j ∈ J, f.val j (z j) / vacuum₂ (z j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_range.mp hj).ne
    simp only [fill,if_neg hne]
  rw [hz,hg',Finset.prod_insert hnJ,hm',hp,hv]
  by_cases hx : z i ∈ B
  · rw [Set.indicator_of_mem (show z ∈ (fun x : Config => x i) ⁻¹' B from hx),hf',
      Set.indicator_of_mem hx,div_self hn',one_mul]
  · rw [Set.indicator_of_notMem (show z ∉ (fun x : Config => x i) ⁻¹' B from hx),
      Set.indicator_of_notMem hx,zero_div,zero_mul]

theorem inserted_inner (i : ℕ) (hb : MeasurableSet B) (f g : Word h)
    (hf : level f ≤ i) (hg : level g ≤ i) :
    ⟪siteEvent i hb (ket f),siteEvent i hb (ket g)⟫_ℂ =
      ⟪ket f,ket g⟫_ℂ * (‖Position.mask hb vacuum₂‖:ℂ)^2 := by
  have hf' := fill_self f i
  have hg' := fill_self g i
  rw [after_level f i hf] at hf'
  rw [after_level g i hg] at hg'
  rw [inserted i hb f hf,inserted i hb g hg,inner_fill,hf',hg',inner_self_eq_norm_sq_to_K]
  rfl

#print axioms siteEvent_bound
#print axioms inserted
#print axioms inserted_inner
end ADM.Gowdy.Position₂
