import TorusPacketOrbit

/-! # Rational charge repair on active modes only

For an exact infinite coherent vector, adding particles on a previously
unoccupied axis would cost infinite relative entropy. This right inverse
uses only characters whose intensity is strictly positive.
-/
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


namespace Active

abbrev Vector := I → ℚ

def weight (i : AllMode) (j : I) : ℚ :=
  Sum.elim (fun _ => 0)
    (fun p : Site × Bool => if p.2 then (p.1.1.val j : ℚ) else -(p.1.1.val j : ℚ)) i

@[simp] theorem weight_cast (i : AllMode) (j : I) :
    (weight i j : ℝ) = component j i := by
  rcases i with i|⟨i,(_|_)⟩ <;> simp [weight,component]

def col (α : Labels) (i : AllMode) : Vector :=
  if α i = 0 then 0 else weight i

def row (α : Labels) := Finsupp.linearCombination ℚ (col α)

structure Lift (α : Labels) where
  map : Vector →ₗ[ℚ] (AllMode →₀ ℚ)
  exact_on : ∀ d ∈ LinearMap.range (row α), row α (map d) = d

theorem lift_exists (α : Labels) : Nonempty (Lift α) := by
  let F := row α
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨k,hk⟩ := (LinearMap.range F).subtype.exists_leftInverse_of_injective
    (LinearMap.range F).ker_subtype
  refine ⟨⟨g.comp k,?_⟩⟩
  intro d hd
  let v : LinearMap.range F := ⟨d,hd⟩
  have ht : k d = v := LinearMap.congr_fun hk v
  rw [LinearMap.comp_apply,ht]
  exact congrArg Subtype.val (LinearMap.congr_fun hg v)

variable {α : Labels}

def Lift.slots (L : Lift α) : Finset AllMode :=
  Finset.univ.biUnion fun j : I => (L.map (Pi.single j 1)).support

theorem Lift.expand (L : Lift α) (d : Vector) (i : AllMode) :
    L.map d i = ∑ j, d j * L.map (Pi.single j 1) i := by
  have he : d = ∑ j : I, d j • (Pi.single j 1 : Vector) := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  conv_lhs => rw [he,map_sum,Finsupp.coe_finset_sum,Finset.sum_apply]
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem Lift.support (L : Lift α) (d : Vector) : (L.map d).support ⊆ L.slots := by
  intro i hi
  by_contra h
  apply Finsupp.mem_support_iff.mp hi
  rw [L.expand]
  apply Finset.sum_eq_zero
  intro j hj
  have hz : i ∉ (L.map (Pi.single j 1)).support := fun hg =>
    h (Finset.mem_biUnion.mpr ⟨j,hj,hg⟩)
  rw [Finsupp.notMem_support_iff.mp hz,mul_zero]

def modes (S : Finset Site) := Finset.univ.map (embed S)

theorem covers (A : Finset AllMode) :
    ∀ᶠ S : Finset Site in atTop, A ⊆ modes S := by
  have hb : ∀ᶠ S : Finset Site in atTop, ∀ i ∈ A, i ∈ modes S := by
    refine (eventually_all_finset A).mpr fun i _ => ?_
    filter_upwards [eventually_seen i] with S hi
    obtain ⟨k,rfl⟩ := hi
    exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
  exact hb.mono fun _ hi i => hi i

/-- One scalar correction on each active slot, no change on inactive ones. -/
def Lift.change (L : Lift α) (d : Vector) (i : AllMode) : ℚ :=
  if α i = 0 then 0 else L.map d i

theorem Lift.undo (L : Lift α) {d : Vector} (hd : d ∈ LinearMap.range (row α))
    (hs : L.slots ⊆ modes S) : ∑ i ∈ modes S, L.change d i • weight i = d := by
  have he := L.exact_on d hd
  rw [row,Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _
    ((L.support d).trans hs) _ (by intros; simp)] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  by_cases hi : α i = 0 <;> simp [Lift.change,col,hi]

theorem Lift.off (L : Lift α) (d : Vector) {i : AllMode} (hi : i ∉ L.slots) :
    L.change d i = 0 := by
  have hz := Finsupp.notMem_support_iff.mp (fun k => hi (L.support d k))
  simp [change,hz]

theorem Lift.limit {ι : Type} {l : Filter ι} (L : Lift α) (i : AllMode)
    {d : ι → Vector} (hd : ∀ j, Tendsto (fun a => (d a j : ℝ)) l (𝓝 0)) :
    Tendsto (fun a => (L.change (d a) i : ℝ)) l (𝓝 0) := by
  by_cases hi : α i = 0
  · simp only [change,hi,if_true,Rat.cast_zero]
    exact tendsto_const_nhds
  · simp only [change,if_neg hi,L.expand (d _),Rat.cast_sum,Rat.cast_mul]
    simpa only [zero_mul,Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun j _ =>
        (hd j).mul_const (L.map (Pi.single j 1) i : ℝ)

#print axioms lift_exists
#print axioms Lift.undo
#print axioms Lift.limit

end Active

end ADM.Quantum.AntiWick.Infinite.Packet
