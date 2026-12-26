import Formal.ClockInterveneBatch

/-! Stationary replicas need only a random phase shared by the two pair
sources. Every proper subset of the four qubits misses the difference
from a stationary product preparation in these examples. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def unitPhase (k : Pair) := sgn k.1 * turn k.2 true

theorem unit_norm (k : Pair) : unitPhase k * conj (unitPhase k) = 1 := by
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> simp [unitPhase,sgn,turn]

def attach (z : ℂ) (x : Bool) : ℂ := if x then z else 1

theorem attach_norm {z : ℂ} (h : z * conj z = 1) (x : Bool) :
    attach z x * conj (attach z x) = 1 := by cases x <;> simp [attach,h]

def rotate (k : Pair) (ρ : Table Pair) : Table Pair :=
  fun p q => attach (unitPhase k) p.1 * conj (attach (unitPhase k) q.1) * ρ p q

theorem rotate_state {ρ : Table Pair} (s : State ρ) (k : Pair) : State (rotate k ρ) := by
  constructor
  · simpa only [total,rotate,attach_norm (unit_norm k),one_mul] using s.one
  obtain ⟨D,inst,v,h⟩ := s.gram
  refine ⟨D,inst,fun p t => attach (unitPhase k) p.1 * v p t,?_⟩
  intro i j
  simp only [rotate,h i j,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def localAngle (k : Pair) (x : Box) :=
  attach (unitPhase k) x.1.1 * attach (unitPhase k) x.2.1

theorem local_average (i j : Box) :
    (∑ k : Pair, localAngle k i * conj (localAngle k j)) =
      if energy (alice i) = energy (alice j) then 4 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,alice,energy,sumLaw,localAngle]
  rcases i with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases j with ⟨⟨e,f⟩,⟨g,h⟩⟩
  cases a <;> cases c <;> cases e <;> cases g <;> norm_num [charge,attach,unitPhase,turn,sgn] <;> ring

theorem same_shift (p q : Pair) (h : ends p q) :
    energy p - energy q = 2 * (charge p.1 - charge q.1) := by
  rcases h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp
  all_goals norm_num [energy,sumLaw,low,high,charge]

theorem local_simulation {a b : Table Pair} (p : Sparse a) (q : Sparse b) (i j : Box) :
    cut whole (tensor a b) i j =
      (∑ k : Pair, tensor (rotate k a) (rotate k b) i j) / 4 := by
  have h : (∑ k : Pair, tensor (rotate k a) (rotate k b) i j) =
      (∑ k : Pair, localAngle k i * conj (localAngle k j)) * tensor a b i j := by
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by
      simp only [tensor,withProgram,rotate,localAngle,map_mul]
      ring
  rw [h,local_average,cut]
  by_cases m : tensor a b i j = 0
  · simp [m]
  have s := same_shift i.1 j.1 (p _ _ (left_ne_zero_of_mul m))
  have r := same_shift i.2 j.2 (q _ _ (right_ne_zero_of_mul m))
  have e : whole i = whole j ↔ energy (alice i) = energy (alice j) := by
    change energy i.1 + energy i.2 = energy j.1 + energy j.2 ↔
      charge i.1.1 + charge i.2.1 = charge j.1.1 + charge j.2.1
    constructor <;> intro g <;> linarith
  simp only [e]
  split <;> ring

theorem shared_randomness (i j : Box) :
    shadow i j = (∑ k : Pair, tensor (rotate k (pairDM false false))
      (rotate k (pairDM false false)) i j) / 4 :=
  local_simulation bell_sparse bell_sparse i j

/-- The two exceptional matrix elements flip all four bits. -/
abbrev unchangedBit (i j : Box) :=
  i.1.1 = j.1.1 ∨ i.1.2 = j.1.2 ∨ i.2.1 = j.2.1 ∨ i.2.2 = j.2.2

theorem forget_one {ρ : Table Box} {c : ℂ}
    (h : ∀ i j, ρ i j - separate ρ i j = c * corner i j)
    {F : Table Box} (g : ∀ i j, F i j ≠ 0 → unchangedBit i j) :
    weight ρ F = weight (separate ρ) F := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : F j i = 0
  · simp [e]
  have m := g _ _ e
  have a : ¬(i = slot low ∧ j = slot high) := by
    rintro ⟨rfl,rfl⟩
    exact (by decide : ¬unchangedBit (slot high) (slot low)) m
  have b : ¬(i = slot high ∧ j = slot low) := by
    rintro ⟨rfl,rfl⟩
    exact (by decide : ¬unchangedBit (slot low) (slot high)) m
  have z := h i j
  rw [show corner i j = 0 by simp [corner,a,b],mul_zero] at z
  rw [sub_eq_zero.mp z]

end ClockNetwork.Intervene.PairTest
