import TorusShellWeighted

/-! # Shrinking calibrated tests on the excited section -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def screen (α : Labels) (R : ℝ) (S : Finset Site) : Set Labels :=
  {z | ∀ j : Mode S, ‖z (embed S j) - α (embed S j)‖ < R * min 1 (aperture b ρ (embed S j))}

theorem screen_shrink (α : Labels) {U : Set Labels} (hu : U ∈ 𝓝 α) :
    ∃ T : Finset Site, ∃ r > 0, ∀ (S : Finset Site), T ⊆ S → ∀ R ≤ r, screen b ρ α R S ⊆ U := by
  rw [nhds_pi] at hu
  obtain ⟨J,V,hv,hsub⟩ := Filter.mem_pi'.mp hu
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j ∈ J, Metric.ball (α j) ε ⊆ V j := by
    refine (eventually_all_finset J).mpr fun j _ => ?_
    obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hv j)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with t ht
    exact (Metric.ball_subset_ball ht.le).trans hd
  obtain ⟨r,hr',hr⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and hr).exists
  have hs : ∀ᶠ S : Finset Site in atTop, ∀ j ∈ J, ∃ k, embed S k = j :=
    (eventually_all_finset J).mpr fun j _ => Packet.eventually_seen j
  obtain ⟨T,ht⟩ := eventually_atTop.1 hs
  refine ⟨T,r,hr',fun S hS R hR z hz => hsub (fun j hj => ?_)⟩
  apply hr j hj
  obtain ⟨k,rfl⟩ := ht S hS j hj
  rw [Metric.mem_ball,dist_eq_norm]
  refine (hz k).trans_le ?_
  have hh := mul_le_mul_of_nonneg_right hR (le_min zero_le_one (aperture_pos b ρ (embed S k)).le)
  exact hh.trans (mul_le_of_le_one_right hr'.le (min_le_left _ _))

theorem screen_orbit (α : Labels) {R : ℝ} (hr : 0 < R) (S : Finset Site) :
    screen b ρ α R S ⊆
      orbitTest b ρ S R (rawQ b ρ 1 α) (rawP b ρ 1 α) := by
  intro y hy
  have h (j : Mode S) : ‖y (embed S j) - α (embed S j)‖ ≤ R * aperture b ρ (embed S j) :=
    (hy j).le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le)
  have hs (g : Fin 5) := shear_error b ρ (z:=y) (y:=α) (g:=g) (R:=R) (h (.inl g))
  have hw (i : Site) (hi : i ∈ S) :=
    standing_error b ρ (z:=y) (y:=α) (i:=i) (R:=R) (fun d => h (.inr (⟨i,hi⟩,d)))
  have hm (i : Site) (u : Slots) : moved 0 i u = u.2 i := by
    funext k
    fin_cases k <;> simp [moved,LocalHessian.phase,spin]
  refine ⟨0,⟨fun g => (hs g).1,?_⟩,⟨fun g => (hs g).2,?_⟩⟩
  · intro i hi
    rw [hm]
    exact (hw i hi).1
  intro i hi
  rw [hm]
  exact (hw i hi).2

theorem screen_fits {α : Labels} (ha : Packet.Balanced α) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ S : Finset Site in atTop, ∃ z : Mode S → ℂ,
      Packet.Admissible z ∧ Packet.Fits z (screen b ρ α R S) := by
  let δ (j : AllMode) := R * min 1 (aperture b ρ j)
  have hd (j) : 0 < δ j := mul_pos hr (lt_min zero_lt_one (aperture_pos b ρ j))
  filter_upwards [weighted_grid ha hd] with S hS
  obtain ⟨z,hz,hzi⟩ := hS
  have hf : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : Mode S, ε + ‖z j - α (embed S j)‖ < δ (embed S j) := by
    refine eventually_all.mpr fun j => ?_
    have ht := sub_pos.mpr (hzi j)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)]
      with ε hε using lt_sub_iff_add_lt.mp hε
  obtain ⟨ε,hε,hf⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and hf).exists
  refine ⟨z,hz,ε,hε,fun y hy j => ?_⟩
  have hl := (pi_norm_lt_iff hε).mp hy j
  simp only [Pi.sub_apply,Function.comp_apply,norm_sub_rev (z j)] at hl
  exact (norm_sub_le_norm_sub_add_norm_sub (y (embed S j)) (z j) (α (embed S j))).trans_lt
    ((add_lt_add_right hl _).trans (hf j))

#print axioms screen_shrink
#print axioms screen_fits

end ADM.Quantum.AntiWick.Infinite.Shell
