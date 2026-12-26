import Formal.ClockResidentUnconditional

/-! Read just one predetermined cell without checking its neighbours.
Include every row, even when this cell is far from the unique fault. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset StillGround ComplexConjugate
variable {n : ℕ} (h : 2 ≤ n) (i : Fin n)

include h in
theorem active (v : Legal n) :
    Good (StillGround.flip i v.val) ↔ gate v.val i = true := by
  constructor
  · intro g
    obtain ⟨k,hk⟩ := card_eq_one.mp v.property
    by_contra off
    rw [gate_iff h hk] at off
    have b : bad v.val i = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,← fault,hk,mem_singleton]
      exact fun he => off (.inl he)
    have c : bad v.val (ahead i) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,← fault,hk,mem_singleton]
      exact fun he => off (.inr ((before_iff i k).mpr he.symm).symm)
    obtain ⟨l,hl⟩ := card_eq_one.mp g
    have l₁ : i = l := by
      rw [← mem_singleton,← hl,fault,flip_fault h]
      simp [b]
    have l₂ : ahead i = l := by
      rw [← mem_singleton,← hl,fault,flip_fault h]
      simp [c]
    exact (sep h i).2 (l₂.trans l₁.symm)
  · intro e
    rw [← show link i v.val = StillGround.flip i v.val by simp [link,e],Good,preserves h]
    exact v.property

variable [NeZero n]
include h

theorem four : (∑ v : Legal n, if gate v.val i then (1:ℝ) else 0) = 4 := by
  rw [← Equiv.sum_comp coords (fun v : Legal n => if gate v.val i then (1:ℝ) else 0),
    Fintype.sum_prod_type]
  have e (b : Bool) (j : Fin n) : (if gate (coords (b,j)).val i then (1:ℝ) else 0) =
      (if j = i then 1 else 0) + (if j = ahead i then 1 else 0) := by
    change (if gate (stripe b j.val) i then (1:ℝ) else 0) = _
    simp only [gate_iff h (sole b j),eq_comm (a := i) (b := back j),before_iff]
    by_cases t : j = i
    · subst j
      simp [Ne.symm (sep h i).2]
    · simp [t,Ne.symm t]
  simp [e,sum_add_distrib]
  norm_num

theorem contribution (v : Legal n) (u : Data n) :
    (Axes.fixed i).O (ray plain 1) (row plain (v,u)) =
    if gate v.val i then (q:ℂ) else 0 := by
  have d : BlankAt plain i := fun a t => plain_dark a t _
  rw [row,paired_value (on_support _ _) (Axes.fixed i) _ _ i rfl d,if_pos (faithful _ _ _)]
  simp [ray,valid,active h i v]

theorem unselected :
    (Law.inner (ray plain 1) ((Axes.fixed i).O (ray plain 1))).re =
      4 * q * Fintype.card (Data n) := by
  let f := ray (plain (n := n)) 1
  rw [Law.inner,Complex.re_sum]
  rw [sum_rows plain (fun z => (conj (f z) * (Axes.fixed i).O f z).re)
    (fun z hz => by simp [f,on_support plain 1 z hz]),Fintype.sum_prod_type]
  have each (v : Legal n) (u : Data n) :
      (conj (f (row plain (v,u))) * (Axes.fixed i).O f (row plain (v,u))).re =
        (if gate v.val i then 1 else 0) * q := by
    have k : f (row plain (v,u)) = 1 := if_pos ((listed _ _).mpr ⟨_,rfl⟩)
    rw [k,map_one,one_mul,contribution h i]
    cases gate v.val i <;> simp
  simp only [each,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,four h i]
  ring

omit h in
theorem ground_mass : Law.mass (ray (plain (n := n)) 1) =
    (2*n:ℝ) * Fintype.card (Data n) := by
  have v := average (plain (n := n)) 1 (fun _ => 1)
  simpa [Law.mass,count] using v

def single (i : Fin n) :=
  Law.mass ((Axes.fixed i).plus (ray plain 1)) / Law.mass (ray (plain (n := n)) 1)

theorem prediction : single i = 1/2 + q/n := by
  rw [single,Port.born,unselected h i,ground_mass]
  have p : (0:ℝ) < Fintype.card (Data n) := by exact_mod_cast Fintype.card_pos
  have t : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  ring

theorem distinct {R : Type} [Fintype R] (F : R → V n) (B : R → Mask n)
    (adj : neighbours F B = mass F) (hf : 0 < mass F) :
    plus (Axes.fixed i) F / mass F < single i := by
  rw [one_site _ B i adj hf,prediction h i]
  exact lt_add_of_pos_right _ (div_pos q_pos (by exact_mod_cast NeZero.pos n))

omit h in
theorem six (k : Fin 6) : 0.61785 < single k ∧ single k < 0.61786 := by
  rw [prediction (by decide) k]
  have v : 0.707106 < q ∧ q < 0.707107 := by constructor <;> nlinarith [q_pos,q_sq]
  norm_num
  constructor <;> linarith

end ClockNetwork.Resident.Ring.Parity
