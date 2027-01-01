import SliceFluxPatchMargin

/-!
# Local flattening of a periodic spacelike graph

We can leave the surface unchanged around the full source support,
and make the change uniformly as small in height as desired.
-/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000


theorem flatten_near {T : R} (h : Spacelike T) (F : Data) (x : Point)
    (hf : ∀ᶠ y in 𝓝 x, ZeroAt F y) {η : ℝ} (hη : 0 < η) :
    ∃ V : R, Spacelike V ∧ (∀ᶠ y in 𝓝 x, eval y V = eval x T) ∧
      (∀ y, (∀ᶠ z in 𝓝 y, eval z V = eval z T) ∨ (∀ᶠ z in 𝓝 y, ZeroAt F z)) ∧
      ∀ y, |eval y V - eval y T| < η := by
  have he (y z : Point) (e : ∀ f : R, eval y f = eval z f) (hy : ZeroAt F y) : ZeroAt F z :=
    ⟨fun j k => (e _).symm.trans (hy.1 j k),fun j k => (e _).symm.trans (hy.2 j k)⟩
  obtain ⟨b,hb,hx,hl⟩ := Patch.localized hf he
  obtain ⟨δ,hδ,hm⟩ := Patch.margin h b
  let ε := min η δ / 4
  have hp : 0 < ε := by unfold ε; positivity
  have heδ : 2*ε < δ := by unfold ε; linarith [min_le_right η δ]
  have heη : 2*ε < η := by unfold ε; linarith [min_le_left η δ]
  let c := eval x T
  refine ⟨Patch.change T b ε c,Patch.change_space hb c hp heδ hm,?_,?_,?_⟩
  · have h₀ : |eval x T-c| < ε := by simpa [c] using hp
    have hc : Continuous (fun z => |eval z T-c|) :=
      ((smooth T).continuous.sub continuous_const).abs
    filter_upwards [hx,hc.continuousAt.eventually (gt_mem_nhds h₀)] with y hy hz
    have hu : |(eval y T-c)/ε| ≤ 1 := by
      rw [abs_div,abs_of_pos hp,div_le_one hp]
      exact le_of_lt hz
    rw [Patch.change,map_sub,map_mul,hy,one_mul]
    change eval y T - ε * Patch.sat ((eval y T-c)/ε) = c
    rw [Patch.sat_near hu,mul_div_cancel₀ _ hp.ne',sub_sub_cancel]
  · intro y
    refine (hl y).imp_left fun hy => ?_
    filter_upwards [hy] with z hz
    rw [Patch.change,map_sub,map_mul,hz,zero_mul,sub_zero]
  intro y
  rw [Patch.change,map_sub,map_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (hb y).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hb y).2).trans_lt ?_
  change |ε * Patch.sat ((eval y T-c)/ε)| < η
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (Patch.sat_bound _) hp.le).trans_lt (by linarith)

theorem flatten {T : R} (h : Spacelike T) (F : Data) (x : Point)
    (hf : ∀ᶠ y in 𝓝 x, ZeroAt F y) :
    ∃ V : R, Spacelike V ∧ (∀ᶠ y in 𝓝 x, eval y V = eval x T) ∧
      ∀ y, ¬ ZeroAt F y → ∀ᶠ z in 𝓝 y, eval z V = eval z T := by
  obtain ⟨V,hv,hx,hl,_⟩ := flatten_near h F x hf zero_lt_one
  exact ⟨V,hv,hx,fun y hy => (hl y).resolve_right (fun he => hy he.self_of_nhds)⟩

#print axioms local_cut
#print axioms flatten_near
#print axioms flatten
end ADM.Slice.GraphFlux
