import TorusPacketRounding

/-! # Growing complete sections with vanishing intensity and position errors -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


/-- A complete finite section, with both signs, plus the shear modes. -/
structure Tile where
  sectionSet : Finset Site
  z : Mode sectionSet → ℂ
  valid : Admissible z

def Tile.full (t : Tile) : Labels := Function.extend (embed t.sectionSet) t.z 0

@[simp] theorem Tile.full_embed (t : Tile) (i : Mode t.sectionSet) :
    t.full (embed t.sectionSet i) = t.z i := (embed _).injective.extend_apply t.z 0 i

theorem Tile.full_off (t : Tile) (i : Site) (b : Bool) (hi : i ∉ t.sectionSet) :
    t.full (.inr (i,b)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨(_ | ⟨⟨k,hk⟩,_⟩),he⟩
  · simp at he
  · simp at he
    exact hi (he.1 ▸ hk)

def Tile.cylinder (t : Tile) (r : ℝ) : Set Labels :=
  {y | ‖t.z - y ∘ embed t.sectionSet‖ < r}

theorem Tile.fits (t : Tile) {r : ℝ} (hr : 0 < r) : Fits t.z (t.cylinder r) :=
  ⟨r,hr,fun _ he => he⟩

theorem Tile.mem_cylinder (t : Tile) {r : ℝ} (hr : 0 < r) :
    t.full ∈ t.cylinder r := by
  have he : t.full ∘ embed t.sectionSet = t.z := funext t.full_embed
  simp [cylinder,he,hr]

def tolerance (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem eventually_axes : ∀ᶠ S : Finset Site in atTop, HasAxes S := by
  unfold HasAxes
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop ({axis j} : Finset Site)] with S hS
  exact hS (Finset.mem_singleton_self _)

theorem eventually_seen (i : AllMode) :
    ∀ᶠ S : Finset Site in atTop, ∃ k : Mode S, embed S k = i := by
  rcases i with i | ⟨i,b⟩
  · exact Eventually.of_forall fun _ => ⟨.inl i,rfl⟩
  · filter_upwards [eventually_ge_atTop ({i} : Finset Site)] with S hS
    exact ⟨.inr (⟨i,hS (Finset.mem_singleton_self _)⟩,b),rfl⟩

/-- Only the total charge of each complete section needs to tend to zero.
Neither of the two unsigned sums needs to converge separately. -/
theorem Balanced.tiles {α : Labels} (ha : Balanced α) :
    ∃ t : ℕ → Tile, Tendsto (fun n => (t n).sectionSet) atTop atTop ∧
      ∀ n, α ∈ (t n).cylinder (tolerance n) := by
  obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  have step (n : ℕ) : ∃ t : Tile, R n ⊆ t.sectionSet ∧ α ∈ t.cylinder (tolerance n) := by
    obtain ⟨S,hs,hax,hc⟩ := ((eventually_ge_atTop (R n)).and
      (eventually_axes.and (ha.cost_zero.eventually
        (gt_mem_nhds (pow_pos (tolerance_pos n) 2))))).exists
    obtain ⟨z,hz,he⟩ := grid α hax (tolerance_pos n) hc
    exact ⟨⟨S,z,hz⟩,hs,he⟩
  choose t ht he using step
  exact ⟨t,tendsto_atTop_mono ht hR,he⟩

theorem cylinders_shrink {α : Labels} {t : ℕ → Tile}
    (hs : Tendsto (fun n => (t n).sectionSet) atTop atTop)
    (he : ∀ n, α ∈ (t n).cylinder (tolerance n))
    {U : Set Labels} (hu : U ∈ 𝓝 α) :
    ∀ᶠ n in atTop, (t n).cylinder (tolerance n) ⊆ U := by
  rw [nhds_pi] at hu
  obtain ⟨J,V,hv,hsub⟩ := Filter.mem_pi'.mp hu
  have step (i : AllMode) :
      ∀ᶠ n in atTop, ∀ y ∈ (t n).cylinder (tolerance n), y i ∈ V i := by
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hv i)
    filter_upwards [hs.eventually (eventually_seen i),
      tolerance_zero.eventually (gt_mem_nhds (half_pos hε))] with n hk hd
    obtain ⟨k,hk⟩ := hk
    intro y hy
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,← hk]
    have h1 := (pi_norm_lt_iff (tolerance_pos n)).mp
      (show ‖(t n).z - y ∘ embed (t n).sectionSet‖ < tolerance n from hy) k
    have h2 := (pi_norm_lt_iff (tolerance_pos n)).mp
      (show ‖(t n).z - α ∘ embed (t n).sectionSet‖ < tolerance n from he n) k
    simp only [Pi.sub_apply,Function.comp_apply] at h1 h2
    rw [norm_sub_rev] at h1
    have ht := dist_triangle (y (embed _ k)) ((t n).z k) (α (embed _ k))
    simp only [dist_eq_norm] at ht
    exact ht.trans_lt ((add_lt_add h1 h2).trans (by linarith))
  filter_upwards [(eventually_all_finset J).mpr (fun i _ => step i)] with n hn
  exact fun y hy => hsub fun i hi => hn i hi y hy

theorem full_limit {α : Labels} {t : ℕ → Tile}
    (hs : Tendsto (fun n => (t n).sectionSet) atTop atTop)
    (he : ∀ n, α ∈ (t n).cylinder (tolerance n)) :
    Tendsto (fun n => (t n).full) atTop (𝓝 α) := by
  intro U hu
  change ∀ᶠ n in atTop, (t n).full ∈ U
  filter_upwards [cylinders_shrink hs he hu] with n hn using hn ((t n).mem_cylinder (tolerance_pos n))

#print axioms Balanced.tiles
#print axioms full_limit

end ADM.Quantum.AntiWick.Infinite.Packet
