import Formal.RingStar

/-!
Jointly write the X measurement and the Bell measurement as a real
four-sign frame with a classical mask. Completeness holds on the full
padded local Hilbert space for every non-hub station.
-/
noncomputable section
namespace RingSend
open RingObservation RingStation RingTensor RingGraph RingStar RingFrames
open scoped ComplexConjugate

abbrev Message (L : Type) := Legs × Aux L

def mark (r x : Bit) : ℂ := if r = 1 ∧ x = 1 then -1 else 1
def sign (r x : Legs) : ℂ := mark r.1 x.1 * mark r.2 x.2

theorem sign_square (r x : Legs) : sign r x ^ 2 = 1 := by
  unfold sign mark
  split_ifs <;> norm_num

theorem sign_norm (r x : Legs) : ‖sign r x‖ = 1 := by
  unfold sign mark
  split_ifs <;> norm_num

theorem orthogonal (x y : Legs) :
    (∑ r, conj (sign r x / 2) * (sign r y / 2)) = if x = y then 1 else 0 := by
  have h (a b : Bit) : ∑ r, conj (mark r a) * mark r b = if a = b then 2 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two,mark]
  rw [Fintype.sum_prod_type]
  calc
    _ = ((∑ r, conj (mark r x.1) * mark r y.1) *
          (∑ r, conj (mark r x.2) * mark r y.2)) / 4 := by
      rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      simp only [sign,map_div₀,map_ofNat,map_mul]
      ring
    _ = _ := by
      rw [h,h]
      by_cases z : x.1 = y.1 <;> by_cases w : x.2 = y.2 <;> norm_num [Prod.ext_iff,z,w]

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} (S : Star R L)

def mask (i : E) (x : Input L) := x.2 - S.shift i x.1.1
def row (i : E) (r : Message L) (x : Input L) :=
  if mask S i x = r.2 then sign r.1 x.1 / 2 else 0

theorem frame (i : E) : Frame (row S i) := by
  apply entry.mpr
  intro x y
  rw [Fintype.sum_prod_type]
  have d (r : Legs) :
      ∑ w, conj (row S i (r,w) x) * row S i (r,w) y =
      if mask S i y = mask S i x then conj (sign r x.1 / 2) * (sign r y.1 / 2) else 0 := by
    rw [Finset.sum_eq_single_of_mem (mask S i x) (Finset.mem_univ _)
      (by intro w _ ne; simp [row,Ne.symm ne])]
    simp [row]
  simp only [d]
  by_cases m : mask S i y = mask S i x
  · simp only [m,if_true,orthogonal]
    have iff : x.1 = y.1 ↔ x = y := by
      constructor
      · intro z
        unfold mask at m
        rw [z] at m
        exact Prod.ext z (sub_left_inj.mp m).symm
      · exact fun h => by rw [h]
    simp [iff]
  · have ne : x ≠ y := by rintro rfl; exact m rfl
    simp [m,ne]

def offsets (r : E → Message L) (i : E) := (r i).2
def input (R : RingHaar.Ring E) (s : Finset E) (i : E) :=
  (value s i,value s (R.next.symm i))
def flips (r : E → Message L) (s : Finset E) : ℂ :=
  ∏ i ∈ Finset.univ.erase S.hub, sign (r i).1 (input R s i)

omit [Fintype L] [DecidableEq L] in
theorem flips_square (r : E → Message L) (s : Finset E) : flips S r s ^ 2 = 1 := by
  rw [flips,← Finset.prod_pow]
  exact Finset.prod_eq_one fun _ _ => sign_square _ _

omit [Fintype L] [DecidableEq L] in
theorem flips_norm (r : E → Message L) (s : Finset E) : ‖flips S r s‖ = 1 := by
  rw [flips,norm_prod]
  exact Finset.prod_eq_one fun _ _ => sign_norm _ _

instance (w : E → Aux L) : Decidable (S.padded w) := by unfold Star.padded; infer_instance

omit [DecidableEq L] in
theorem heard (r : E → Message L) (s : Finset E) (f : Aux L) :
    (∏ i ∈ Finset.univ.erase S.hub, row S i (r i) (atSite R S.pairs s f i)) =
      if S.padded (offsets r) ∧ f = S.picked (offsets r) s then
        flips S r s * (1 / 2 : ℂ)^(Fintype.card E - 1) else 0 := by
  classical
  split
  · rename_i h
    have d := (S.support _ _ _).mpr h
    calc
      _ = ∏ i ∈ Finset.univ.erase S.hub, sign (r i).1 (input R s i) * (1 / 2 : ℂ) := by
        apply Finset.prod_congr rfl
        intro i hi
        have ok : mask S i (atSite R S.pairs s f i) = (r i).2 := d i (Finset.mem_erase.mp hi).1
        rw [row,if_pos ok,← div_eq_mul_one_div]
        rfl
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem
          (Finset.mem_univ _),Finset.card_univ]
        rfl
  · rename_i h
    have no := mt (S.support _ _ _).mp h
    push Not at no
    obtain ⟨i,ne,q⟩ := no
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
      (if_neg q)

end RingSend
