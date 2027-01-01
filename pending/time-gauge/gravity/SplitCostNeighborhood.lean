import SplitADMStencil

/-! # Uniform finite neighborhoods in all three periodic coordinates -/
noncomputable section
namespace ADM.Split.Cost
open SplitLimit SplitADM Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n r t : ℕ} {x y z : Site n} {κ : Type}

/-- The radius is counted in lattice steps, with wraparound in each direction. -/
def Within (r : ℕ) (x y : Site n) : Prop :=
  ∀ i, ∃ k : ℤ, -(r:ℤ) ≤ k ∧ k ≤ r ∧ y i = x i + k

def Nearby (x y : Site n) := Within 2 x y

def localWords (x : Site n) (l : List (Addr n κ)) := ∀ a ∈ l, Nearby x a.1

theorem Within.refl (r : ℕ) (x : Site n) : Within r x x :=
  fun _ => ⟨0,by omega,by omega,by simp⟩

theorem Within.symm (h : Within r x y) : Within r y x := by
  intro i
  obtain ⟨k,hk,hl,he⟩ := h i
  exact ⟨-k,by omega,by omega,by rw [he,Int.cast_neg,add_neg_cancel_right]⟩

theorem Within.add (h : Within r x y) (g : Within t y z) : Within (r+t) x z := by
  intro i
  obtain ⟨k,hk,hl,he⟩ := h i
  obtain ⟨m,hm,hn,hf⟩ := g i
  exact ⟨k+m,by omega,by omega,by rw [hf,he,add_assoc,Int.cast_add]⟩

theorem Within.mono (h : Within r x y) (hr : r ≤ t) : Within t x y := by
  intro i
  obtain ⟨k,hk,hl,he⟩ := h i
  exact ⟨k,by omega,by omega,he⟩

theorem Within.of_ring (h : RingAt r x y) : Within r x y := by
  obtain ⟨u,rfl,hu⟩ := h
  intro i
  have := hu i
  exact ⟨u i,by omega,by omega,rfl⟩

theorem Nearby.symm (h : Nearby x y) : Nearby y x := Within.symm h

theorem Nearby.close (h : Nearby x y) : Close x y := h 0

theorem localWords.inside {l : List (Addr n κ)} (h : localWords x l) : inside x l :=
  fun a ha => (h a ha).close

/-- One finite covering family, even when the smallest grids have coincident offsets. -/
def ball (r : ℕ) (x : Site n) : Finset (Site n) :=
  univ.image (fun u : Axis → Fin (2*r+1) => x + rot n (fun i => ((u i).val:ℤ) - r))

theorem mem_ball : y ∈ ball r x ↔ Within r x y := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    intro i
    have hi := (u i).isLt
    exact ⟨((u i).val:ℤ)-r,by omega,by omega,rfl⟩
  intro h
  choose k hl hu he using h
  let u : Axis → Fin (2*r+1) := fun i => ⟨(k i + r).toNat,by have := hu i; omega⟩
  refine Finset.mem_image.mpr ⟨u,Finset.mem_univ _,?_⟩
  funext i
  change x i + (((((u i).val:ℤ) - r):ℤ) : ZMod (n+1)) = y i
  have hi : ((u i).val:ℤ) - r = k i := by
    have := hl i
    dsimp only [u]
    omega
  rw [hi,he]

theorem card_ball (r : ℕ) (x : Site n) : (ball r x).card ≤ (2*r+1)^3 := by
  unfold ball
  exact Finset.card_image_le.trans_eq (by simp [Axis])

def neighborhood (x : Site n) := ball 2 x
def overlaps (x : Site n) := ball 4 x

theorem mem_neighborhood : y ∈ neighborhood x ↔ Nearby x y := mem_ball

theorem card_neighborhood (x : Site n) : (neighborhood x).card ≤ 125 := card_ball 2 x

theorem card_overlaps (x : Site n) : (overlaps x).card ≤ 729 := card_ball 4 x

theorem common_site (hx : Nearby x z) (hy : Nearby y z) : y ∈ overlaps x :=
  mem_ball.mpr (Within.add hx (Within.symm hy))

theorem common_letter {l m : List (Addr n κ)} (hl : localWords x l) (hm : localWords y m)
    {a b : Addr n κ} (ha : a ∈ l) (hb : b ∈ m) (he : a.1 = b.1) : y ∈ overlaps x :=
  common_site (hl a ha) (he.symm ▸ hm b hb)

#print axioms Within.refl
#print axioms Within.symm
#print axioms Within.add
#print axioms Within.mono
#print axioms Within.of_ring
#print axioms Nearby.symm
#print axioms Nearby.close
#print axioms localWords.inside
#print axioms mem_ball
#print axioms card_ball
#print axioms mem_neighborhood
#print axioms card_neighborhood
#print axioms card_overlaps
#print axioms common_site
#print axioms common_letter
end ADM.Split.Cost
