import SliceReference

/-! # A common open patch for a compact family of spacetime frames -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

def joint (F : ℝ → Frame) : Set (ℝ × Jet) := {p | p.2 ∈ (F p.1).dom}

def common (F : ℝ → Frame) (K : Set ℝ) : Set Jet := {z | ∀ a ∈ K, z ∈ (F a).dom}

variable {F : ℝ → Frame} {K : Set ℝ} {a : ℝ}

theorem common_open (hf : IsOpen (joint F)) (hk : IsCompact K) :
    IsOpen (common F K) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have he : K ×ˢ ({z} : Set Jet) ⊆ joint F := by
    rintro ⟨b,y⟩ ⟨hb,hy⟩
    obtain rfl : y = z := hy
    exact hz b hb
  obtain ⟨A,B,_,hB,hA,hzB,h⟩ := generalized_tube_lemma hk isCompact_singleton hf he
  exact mem_of_superset (hB.mem_nhds (hzB (mem_singleton z))) fun _ hy b hb =>
    h (show (b,_) ∈ A ×ˢ B from ⟨hA hb,hy⟩)

theorem common_subset (F : ℝ → Frame) (ha : a ∈ K) :
    common F K ⊆ (F a).dom := fun _ hz => hz a ha

/-- Every parameter uses the same open jet domain. The actual metric,
normal and spatial index raising maps are unchanged. -/
def restrictFrame (F : ℝ → Frame) {K : Set ℝ} (hf : IsOpen (joint F)) (hk : IsCompact K)
    {a : ℝ} (ha : a ∈ K) : Frame where
  dom := common F K
  isOpen := common_open hf hk
  g := (F a).g
  n := (F a).n
  up := (F a).up
  smooth := (F a).smooth.mono (common_subset F ha)
  smoothUp := (F a).smoothUp.mono (common_subset F ha)
  sym z hz := (F a).sym z (hz a ha)
  unit z hz := (F a).unit z (hz a ha)
  orth z hz := (F a).orth z (hz a ha)
  pos z hz := (F a).pos z (hz a ha)
  raise z hz := (F a).raise z (hz a ha)

theorem restrict_scalar (hf : IsOpen (joint F)) (hk : IsCompact K) (ha : a ∈ K)
    {v : V} (hv : Dual.Covered (restrictFrame F hf hk ha) v) :
    Dual.scalar (restrictFrame F hf hk ha) v = Dual.scalar (F a) v := by
  have he : Dual.Covered (F a) v := by
    obtain ⟨L,hL⟩ := hv
    exact ⟨L,common_subset F ha hL⟩
  rw [Dual.scalar,if_pos hv,Dual.scalar,if_pos he]
  rfl

#print axioms common_open
#print axioms restrictFrame
#print axioms restrict_scalar

end ADM.Slice.Family
