import Formal.ClockProgram

/-!
On a dormant site add the one-site projector perpendicular to the
specified input vector. Its squared form is summed over both orders of
the two bit values and divided by two. The network Hamiltonian itself
uses only the bit at the site whose response is tested or written.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]
variable (F : Board G B) (h : Field V)

abbrev Wave (G : SimpleGraph V) (B : Type) := (V → Bool) → State G B → ℂ

def mismatch (u : Wave G B) (p : V → Bool) (i : V) (b : Bool) (a : State G B) : ℂ :=
  if a.2 i = none then
    h.amp i b * u p a - h.amp i (p i) * u (Function.update p i b) a else 0

def fieldCost (u : Wave G B) : ℝ :=
  (∑ p, ∑ i, ∑ b, ∑ a, Complex.normSq (mismatch h u p i b a)) / 2

def energy (u : Wave G B) := (∑ p, Token.energy (run F p) (u p)) + fieldCost h u

theorem cost_nn (u : Wave G B) : 0 ≤ fieldCost h u :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by norm_num)

theorem nonneg (u : Wave G B) : 0 ≤ energy F h u :=
  add_nonneg (sum_nonneg fun _ _ => Token.nonneg _ _) (cost_nn h u)

theorem field_zero (u : Wave G B) :
    fieldCost h u = 0 ↔ ∀ p i b a, mismatch h u p i b a = 0 := by
  let z := fun p i b a => Complex.normSq (mismatch h u p i b a)
  have n (p i b a) : 0 ≤ z p i b a := Complex.normSq_nonneg _
  have m (p i b) : 0 ≤ ∑ a, z p i b a := sum_nonneg fun _ _ => n _ _ _ _
  have r (p i) : 0 ≤ ∑ b, ∑ a, z p i b a := sum_nonneg fun _ _ => m _ _ _
  have t (p) : 0 ≤ ∑ i, ∑ b, ∑ a, z p i b a := sum_nonneg fun _ _ => r _ _
  change (∑ p, ∑ i, ∑ b, ∑ a, z p i b a) / 2 = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (by norm_num),sum_eq_zero_iff_of_nonneg (fun _ _ => t _)]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun p => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => r p _)]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun i => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => m p i _)]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun b => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => n p i b _)]
  simp only [z,mem_univ,forall_const,Complex.normSq_eq_zero]

theorem zero (u : Wave G B) : energy F h u = 0 ↔
    (∀ p, Token.energy (run F p) (u p) = 0) ∧ ∀ p i b a, mismatch h u p i b a = 0 := by
  have nn (p : V → Bool) (_ : p ∈ univ) : 0 ≤ Token.energy (run F p) (u p) := Token.nonneg _ _
  rw [energy,add_eq_zero_iff_of_nonneg (sum_nonneg nn) (cost_nn h u),
    sum_eq_zero_iff_of_nonneg nn,field_zero]
  simp only [mem_univ,forall_const]

def family (c : ℂ) : Wave G B := fun p => flat (run F p) (c * init h p)

theorem family_zero (c : ℂ) : energy F h (family F h c) = 0 := by
  refine (zero _ _ _).mpr ⟨fun p => flat_zero _ _,fun p i b a => ?_⟩
  unfold mismatch
  split
  next d =>
    have e : Valid (run F p) a.1 a.2 ↔ Valid (run F (Function.update p i b)) a.1 a.2 :=
      ⟨dormant d (fun _ n => (Function.update_of_ne n ..).symm),
       dormant d (fun _ n => Function.update_of_ne n ..)⟩
    simp only [family,flat,e]
    split
    · linear_combination c * init_compatible h p i b
    simp
  rfl

variable (track : Track G)
include track

theorem unique (j : V) (u : Wave G B) :
    energy F h u = 0 ↔ ∃ c : ℂ, u = family F h c := by
  constructor
  · intro e
    obtain ⟨k,m⟩ := (zero _ _ _).mp e
    let a : State G B := (j,blank G B)
    have compat : Compatible h (fun p => u p a) := by
      intro p i b
      have z := m p i b a
      rw [mismatch,if_pos (show a.2 i = none from rfl)] at z
      exact sub_eq_zero.mp z
    obtain ⟨c,hc⟩ := product_only _ _ compat
    refine ⟨c,?_⟩
    funext p
    obtain ⟨z,hz⟩ := (Token.unique _ track j _).mp (k p)
    have g : z = c * init h p := by
      have eq := hc p
      rw [hz,flat,if_pos (show Valid (run F p) a.1 a.2 from valid_blank _ _)] at eq
      exact eq
    rw [hz,g]; rfl
  rintro ⟨c,rfl⟩
  exact family_zero _ _ _

end ClockNetwork.Program
