import TorusGravitonBase
import TorusFluctUnitVacuum

/-! # Two distinguished occupation numbers on the full Fock space -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Fluct (Rest seat E_coord seats_cover)
variable {p q : AllMode} {r : AllOcc}

/-- Occupations a and b in the two distinguished slots, plus a spectator multiset. -/
def seated (p q : AllMode) (a b : ℕ) (r : AllOcc) : AllOcc :=
  Multiset.replicate a p + (Multiset.replicate b q + r)

theorem seated_swap (p q : AllMode) (a b : ℕ) (r : AllOcc) :
    seated p q a b r = seated q p b a r := add_left_comm _ _ _

theorem seated_cover (p q : AllMode) (μ : AllOcc) :
    ∃ a b r, p ∉ r ∧ q ∉ r ∧ μ = seated p q a b r := by
  obtain ⟨a,u,rfl⟩ := seats_cover p μ
  obtain ⟨b,r,hr⟩ := seats_cover q u.val
  have hp := u.property
  rw [hr,seat,Multiset.mem_add] at hp
  exact ⟨a,b,r.val,(not_or.mp hp).2,r.property,by rw [seat,hr]; rfl⟩

def restWith (h : p ≠ q) (hp : p ∉ r) (b : ℕ) : Rest p :=
  ⟨Multiset.replicate b q + r, by
    rw [Multiset.mem_add,Multiset.mem_replicate]
    exact not_or.mpr ⟨fun e => h e.2,hp⟩⟩

theorem slot_coord_left (h : p ≠ q) (hp : p ∉ r) (a b n m : ℕ) (x : Space) :
    Fluct.E p n m x (seated p q a b r) = if a = n then x (seated p q m b r) else 0 :=
  E_coord p n m a (restWith h hp b) x

theorem slot_coord_right (h : p ≠ q) (hq : q ∉ r) (a b n m : ℕ) (x : Space) :
    Fluct.E q n m x (seated p q a b r) = if b = n then x (seated p q a m r) else 0 := by
  rw [seated_swap,seated_swap p q a m,slot_coord_left h.symm hq]

/-- The two independent one-slot matrix units commute even off the physical sector. -/
theorem slots_commute (h : p ≠ q) (a b c d : ℕ) :
    Commute (Fluct.E p a b) (Fluct.E q c d) := by
  show Fluct.E p a b * Fluct.E q c d = Fluct.E q c d * Fluct.E p a b
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext μ
  obtain ⟨n,m,r,hp,hq,rfl⟩ := seated_cover p q μ
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    slot_coord_left h hp,slot_coord_right h hq,slot_coord_right h hq,slot_coord_left h hp]
  split_ifs <;> rfl

/-- Move both labels from m to a,b. Unequal outputs are used only as intermediate
vectors in the full space when applying a single coordinate multiplier. -/
def block (i : Site) (a b m : ℕ) : Space →L[ℂ] Space :=
  Fluct.E (left i) a m * Fluct.E (right i) b m

theorem block_flip (i : Site) (a b m : ℕ) :
    block i a b m = Fluct.E (right i) b m * Fluct.E (left i) a m :=
  (slots_commute (distinct i) a m b m).eq

theorem block_coord {i : Site} (hl : left i ∉ r) (hr : right i ∉ r)
    (a b n l m : ℕ) (x : Space) :
    block i n l m x (seated (left i) (right i) a b r) =
      if a = n ∧ b = l then x (seated (left i) (right i) m m r) else 0 := by
  rw [block,ContinuousLinearMap.mul_apply,slot_coord_left (distinct i) hl,
    slot_coord_right (distinct i) hr]
  split_ifs <;> simp_all

#print axioms seated_swap
#print axioms seated_cover
#print axioms slot_coord_left
#print axioms slot_coord_right
#print axioms slots_commute
#print axioms block_flip
#print axioms block_coord

end ADM.Quantum.Osgood.Pair
