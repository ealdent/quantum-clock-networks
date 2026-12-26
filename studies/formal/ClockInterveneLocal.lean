import Formal.ClockInterveneOneRead

/-! Check locality without treating the diagonal sign transform as an
available physical gate. Each coupler commutes with every outside
single-site Pauli X and Z, hence acts trivially on the outside algebra. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site Finset

/-- Either an ordinary X flip or a Z test on an outside site. -/
def remote (k : Site) (z : Bool) (f : Vector) : Vector :=
  if z then dial k f else fun x => f (StillGround.flip k x)

def Supported (t : Finset Site) (F : Vector → Vector) :=
  ∀ k ∉ t, ∀ z f, F (remote k z f) = remote k z (F f)

theorem spin_support {i : Site} (hi : FreeSite i) : Supported (contacts i) (spin i) := by
  intro k h z f
  have ne : i ≠ k := by
    intro e
    exact h (e ▸ (StillModel.size i).1)
  cases z
  · funext x
    have eq : rule i x = rule i (StillGround.flip k x) :=
      (neighbourhood i _ _ (by
        intro j hj
        have a : j ≠ k := fun e => h (e ▸ hj)
        simp [StillGround.flip,a])).2
    have commute : StillGround.flip k (StillGround.flip i x) =
        StillGround.flip i (StillGround.flip k x) := by
      funext j
      by_cases a : j = i <;> by_cases b : j = k <;> simp [StillGround.flip,a,b] <;> grind
    simp only [remote,Bool.false_eq_true,if_false,spin,S,phase,← sign_xor,
      StillModel.difference i _ (hi.1 _),eq,commute]
  · exact other_dial ne f

theorem zz_support {i j k : Site} (a : i ≠ k) (b : j ≠ k) (z : Bool) (f : Vector) :
    zz i j (remote k z f) = remote k z (zz i j f) := by
  funext x
  cases z
  · simp [remote,zz,dial,StillGround.flip,a,b]
  · simp [remote,zz,dial]; ring

theorem pair_support {i j : Site} (hi : FreeSite i) (hj : FreeSite j) (a b c : ℝ) :
    Supported (contacts i ∪ contacts j) (mixPair i j a b c) := by
  intro k h z f
  have u : k ∉ contacts i := fun r => h (mem_union_left _ r)
  have v : k ∉ contacts j := fun r => h (mem_union_right _ r)
  have s : i ≠ k := fun e => u (e ▸ (StillModel.size i).1)
  have t : j ≠ k := fun e => v (e ▸ (StillModel.size j).1)
  simp only [mixPair,spin_support hi k u,spin_support hj k v,zz_support s t]
  funext x
  cases z
  · rfl
  · simp [remote,dial]; ring

/-- No term needs unrestricted access to the apparatus. The ancillary
clock result can control a spin flip on its own neighborhood. -/
theorem one_read_contacts :
    Supported (contacts K ∪ contacts B) (exchangeSites hands.1 hands.2.2.1 (by decide)).op ∧
    Supported (contacts B ∪ contacts X₁)
      (exchangeSites hands.2.2.1 hands.2.2.2.1 (by decide)).op ∧
    Supported (contacts X₁ ∪ contacts X₂)
      (halve hands.2.2.2.1 hands.2.2.2.2 (by decide)).op := by
  exact ⟨pair_support hands.1 hands.2.2.1 _ _ _,pair_support hands.2.2.1 hands.2.2.2.1 _ _ _,
    pair_support hands.2.2.2.1 hands.2.2.2.2 _ _ _⟩

end ClockNetwork.Intervene.Relay
