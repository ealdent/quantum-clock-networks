import GowdyVolumeGraphMesh

/-! # Quadratic growth under spatial and field refinement
The q mesh shrinks while its total span stays bounded below. There is
no constraint on the second mesh. The estimates hold uniformly over all
states of the spatially invariant subspace, including varying states.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3000

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}

structure Refines (l : Filter ι) (N m : ι → ℕ) (δ hbar b : ι → ℝ) : Prop where
  sites : Tendsto N l atTop
  mesh : Tendsto δ l (𝓝 0)
  span : ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in l, w ≤ (m i:ℝ) * δ i
  quantum : ∃ u : ℝ, 0 < u ∧ ∀ᶠ i in l, u ≤ |hbar i|
  area : ∃ s : ℝ, ∀ᶠ i in l, s ≤ b i

theorem Refines.standard (hs : Tendsto N l atTop) (hd : Tendsto δ l (𝓝 0))
    (hw : Tendsto (fun i => (m i:ℝ) * δ i) l atTop) {u : ℝ} (hu : u ≠ 0) (s : ℝ) :
    Refines l N m δ (fun _ => u) (fun _ => s) :=
  ⟨hs,hd,⟨1,one_pos,hw.eventually (eventually_ge_atTop 1)⟩,
    ⟨|u|,abs_pos.mpr hu,Eventually.of_forall fun _ => le_rfl⟩,
    ⟨s,Eventually.of_forall fun _ => le_rfl⟩⟩

variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

theorem Refines.lower (h : Refines l N m δ hbar b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x : fixed (A i),
      (N i:ℝ)^2 * c * ‖x‖^2 ≤ (⟪x,(physical (A i)).C (b i) x⟫_ℂ).re := by
  obtain ⟨w,hw,he⟩ := h.span
  obtain ⟨u,hu,hh⟩ := h.quantum
  obtain ⟨s,hb⟩ := h.area
  have ha : 0 < w/8 := by positivity
  refine ⟨meshGap (w/8) u s,meshGap_pos ha hu s,?_⟩
  filter_upwards [he,hh,hb,h.sites.eventually (eventually_ge_atTop 2),
    h.mesh.eventually_lt_const ha] with i hi hi' ht hn hsmall
  have hd : 0 < δ i := pos_of_mul_pos_right (hw.trans_le hi) (Nat.cast_nonneg _)
  exact physical_mesh_lower (δ i) (η i) (hbar i) (b i) ha hu hi' ht hn hd
    hsmall.le (by linarith only [hi])

theorem Refines.uniform (h : Refines l N m δ hbar b) (D : ℝ) :
    ∀ᶠ i in l, ∀ x : fixed (A i),
      D * ‖x‖^2 ≤ (⟪x,(physical (A i)).C (b i) x⟫_ℂ).re := by
  obtain ⟨c,hc,he⟩ := h.lower η
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  have hd : Tendsto (fun i => (N i:ℝ)^2 * c) l atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).atTop_mul_const hc
  filter_upwards [he,hd.eventually (eventually_ge_atTop D)] with i hi hD
  exact fun x => (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans (hi x)

theorem Refines.diverges (h : Refines l N m δ hbar b) (x : ∀ i, fixed (A i))
    (hx : ∀ᶠ i in l, ‖x i‖ = 1) :
    Tendsto (fun i => (⟪x i,(physical (A i)).C (b i) (x i)⟫_ℂ).re) l atTop := by
  refine tendsto_atTop.mpr fun D => ?_
  filter_upwards [h.uniform η D,hx] with i hi hh
  simpa only [hh,one_pow,mul_one] using hi (x i)

#print axioms Refines
#print axioms Refines.standard
#print axioms Refines.lower
#print axioms Refines.uniform
#print axioms Refines.diverges

end ADM.Gowdy.VolumeGraph
