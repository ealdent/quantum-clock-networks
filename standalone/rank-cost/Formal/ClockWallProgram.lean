import Formal.ClockWallLaw
import Formal.ClockInternal

/-!
Add an arbitrary local input qubit to each site of the frustrated
ring. The transverse projector acts only at a blank site. Even with
all colors, qubits and erroneous records the ground ray is unique.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Program
abbrev Wave (n q : ℕ) [NeZero n] [Fact (2 < n)] (B : Type) :=
  (ZMod n → Bool) → Space n q B → ℂ

variable {B : Type} [Fintype B] [NeZero q]
variable (F : Board (graph n) B) (h : Program.Field (ZMod n))

def checkInput (u : Wave n q B) (p : ZMod n → Bool) (i : ZMod n) (b : Bool) (a : Space n q B) :=
  if a.2 i = none then
    h.amp i b * u p a - h.amp i (p i) * u (Function.update p i b) a else 0

def field (u : Wave n q B) :=
  (∑ p, ∑ i, ∑ b, ∑ a, Complex.normSq (checkInput h u p i b a)) / 2

def joint (u : Wave n q B) := (∑ p, energy (run F p) (u p)) + field h u

def product (q : ℕ) (c : ℂ) : Wave n q B := fun p => flat (run F p) (c * init h p)

theorem field_nn (u : Wave n q B) : 0 ≤ field h u :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by norm_num)

theorem all_inputs (u : Wave n q B) :
    field h u = 0 ↔ ∀ p i b a, checkInput h u p i b a = 0 := by
  rw [field,div_eq_zero_iff,or_iff_left (by norm_num)]
  have g (p i b) (_ : b ∈ univ) : 0 ≤ ∑ a, Complex.normSq (checkInput h u p i b a) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have d (p i) (_ : i ∈ univ) : 0 ≤ ∑ b, ∑ a, Complex.normSq (checkInput h u p i b a) :=
    sum_nonneg (g p i)
  rw [sum_eq_zero_iff_of_nonneg (fun p _ => sum_nonneg (d p))]
  simp only [sum_eq_zero_iff_of_nonneg (d _),sum_eq_zero_iff_of_nonneg (g _ _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),mem_univ,
    forall_const,Complex.normSq_eq_zero]

variable (z : (n:ZMod q) ≠ 0)
include z

theorem joint_nn (u : Wave n q B) : 0 ≤ joint F h u :=
  add_nonneg (sum_nonneg fun _ _ => nonneg _ z _) (field_nn ..)

theorem joint_zero (u : Wave n q B) :
    joint F h u = 0 ↔ (∀ p, energy (run F p) (u p) = 0) ∧
      ∀ p i b a, checkInput h u p i b a = 0 := by
  have nn (p) (_ : p ∈ univ) : 0 ≤ energy (run F p) (u p) := nonneg _ z _
  rw [joint,add_eq_zero_iff_of_nonneg (sum_nonneg nn) (field_nn h u),
    sum_eq_zero_iff_of_nonneg nn,all_inputs]
  simp only [mem_univ,forall_const]

theorem product_zero (c : ℂ) : joint F h (product F h q c) = 0 := by
  refine (joint_zero F h z _).mpr ⟨fun p => flat_zero _ z _,fun p i b a => ?_⟩
  unfold checkInput
  split
  next d =>
    have e : Legal (run F p) a ↔ Legal (run F (Function.update p i b)) a := by
      constructor
      · rintro ⟨t,w,v⟩; exact ⟨t,w,dormant d (fun _ n => (Function.update_of_ne n ..).symm) v⟩
      rintro ⟨t,w,v⟩; exact ⟨t,w,dormant d (fun _ n => Function.update_of_ne n ..) v⟩
    simp only [product,flat,e]
    split
    · linear_combination c * init_compatible h p i b
    simp
  rfl

omit z in
theorem unique_joint (size : 1 < q) (c : n.Coprime q) (u : Wave n q B) :
    joint F h u = 0 ↔ ∃ r : ℂ, u = product F h q r := by
  have d := twist size c
  constructor
  · intro e
    obtain ⟨k,m⟩ := (joint_zero F h d _).mp e
    let a : Space n q B := origin 0 0 B
    have compat : Compatible h (fun p => u p a) := by
      intro p i b
      have j := m p i b a
      rw [checkInput,if_pos (show a.2 i = none from rfl)] at j
      exact sub_eq_zero.mp j
    obtain ⟨r,g⟩ := product_only _ _ compat
    refine ⟨r,?_⟩
    funext p
    obtain ⟨s,w,_⟩ := (unique _ size c _).mp (k p)
    have v : s = r * init h p := by
      have y := g p
      rw [w,show a = origin 0 0 B from rfl,starts _ d] at y
      exact y
    rw [w,v]; rfl
  rintro ⟨r,rfl⟩; exact product_zero F h d r

end ClockNetwork.Wall
