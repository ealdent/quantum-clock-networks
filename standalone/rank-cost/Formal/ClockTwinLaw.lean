import Formal.ClockTwinRead

/-!
The observer reports only the two wall positions. Both individual
readings are uniform. Their joint law has a nonconstant cosine
fringe with contrast equal to the squared overlap of the shapes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate Real
def test (j : ZMod n) (D : Twin (Basis n q)) :=
  ∑ y, if located j y then D y y else 0

def sample (t j : ZMod n) (w : Twin (Basis n q)) :=
  ∑ x, ∑ y, if located t x ∧ located j y then Complex.normSq (w x y) else 0

def law (b : Bool) (t j : ZMod n) :=
  (1 + visibility n * (phase b (t-j)).re) / n

variable (t j : ZMod n)

theorem joint_weight (w : Twin (Basis n q)) :
    (sample t j w:ℂ) = test j (block t w) := by
  unfold sample
  rw [sum_comm]
  simp only [test,block,reduced,Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases g : located j y
  · rw [if_pos g]
    refine sum_congr rfl fun x _ => ?_
    by_cases k : located t x <;> simp [k,g,mul_comm,Complex.mul_conj]
  simp [g]

theorem diagonal (g h : Wave n q) (u : ℂ) :
    test j (state g h u) =
      (reduced j g g + reduced j h h + u * reduced j h g + conj u * reduced j g h)/2 := by
  simp only [test,reduced,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun y _ => ?_
  by_cases d : located j y
  · simp only [if_pos d,state,projector]
    ring
  simp [d]

variable (b : Bool)

omit [NeZero q] in
theorem collapse :
    relative b t * conj (relative b j) + conj (relative b t) * relative b j =
      2 * (visibility n:ℂ) * (phase b (t-j)).re := by
  have h := Complex.add_conj (phase b (t-j))
  rw [phase_sub,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  rw [relative,relative,← amplitude_sq,Complex.ofReal_pow,map_mul,map_mul,
    Complex.conj_ofReal,phase_sub]
  linear_combination (amplitude n:ℂ)^2 * h

variable (e : (n:ZMod q) ≠ 0)
include e

theorem prediction : test j (conditioned b q t) = (law b t j:ℂ) := by
  rw [conditioned,diagonal,reverse_entry j (rest n q) (travel b n q),
    rest_at j e,travel_at b j e,overlap_at b j e]
  change (1/(n:ℂ)+1/n+relative b t * conj (relative b j / n) +
    conj (relative b t) * (relative b j / n))/2 = _
  simp only [law,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast,Complex.ofReal_mul,map_div₀,map_natCast]
  linear_combination collapse t j b / (2*(n:ℂ))

theorem joint_law : sample t j (joint b n q) = law b t j / n := by
  apply Complex.ofReal_injective
  rw [joint_weight,Complex.ofReal_div,Complex.ofReal_natCast,← prediction t j b e]
  unfold test
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  split
  · exact density t b e _ _
  exact (zero_div _).symm

omit e [NeZero q] in
theorem law_total : ∑ j, law b t j = 1 := by
  have k : ∑ j, phase b (t-j) = 0 := by
    simp only [phase_sub,← mul_sum,← map_sum,phase_total,map_zero,mul_zero]
  simp only [law,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card,mul_one,← mul_sum,← Complex.re_sum,k,Complex.zero_re,mul_zero,add_zero]
  exact div_self (by exact_mod_cast NeZero.ne n)

omit e [NeZero q] in
theorem law_symmetric : law b t j = law b j t := by
  rw [law,law,show t-j = -(j-t) from (neg_sub ..).symm,phase_neg,Complex.conj_re]

theorem first_prob : ∑ j, sample t j (joint b n q) = 1/(n:ℝ) := by
  simp only [joint_law _ _ b e,← sum_div,law_total]

theorem second_prob : ∑ t, sample t j (joint b n q) = 1/(n:ℝ) := by
  conv_lhs =>
    arg 2; ext t
    rw [joint_law _ _ b e,law_symmetric]
  rw [← sum_div,law_total]

theorem conditional :
    sample t j (joint b n q) / (∑ k, sample t k (joint b n q)) = law b t j := by
  rw [first_prob _ _ e,joint_law _ _ _ e]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

omit [NeZero q] in
theorem support {x y : Basis n q} (h : joint b n q x y ≠ 0) :
    Wall.Legal (rule n) x ∧ Wall.Legal (rule n) y := by
  constructor <;> by_contra d <;>
    simp [joint,share,rest,travel,outside e _ d] at h

omit e [NeZero q] in
theorem belongs {x : Basis n q} (p : Wall.Legal (rule n) x) (z : ℝ) :
    ∑ t, (if located t x then z else 0) = z := by
  obtain ⟨t,d,_⟩ := p
  simp [located,d]

theorem partition :
    (∑ x, ∑ y, Complex.normSq (joint b n q x y)) = ∑ t, ∑ j, sample t j (joint b n q) := by
  let f t j (x y : Basis n q) :=
    if located t x ∧ located j y then Complex.normSq (joint b n q x y) else 0
  have eq (x y : Basis n q) : ∑ t, ∑ j, f t j x y = Complex.normSq (joint b n q x y) := by
    by_cases k : joint b n q x y = 0
    · simp [f,k]
    have v := support b e k
    have d (t) : ∑ j, f t j x y =
        if located t x then Complex.normSq (joint b n q x y) else 0 := by
      by_cases p : located t x
      · simp only [f,p,true_and,if_true,belongs v.2]
      simp [f,p]
    simp only [d,belongs v.1]
  rw [← Fintype.sum_prod_type' (fun x y => Complex.normSq (joint b n q x y)),
      ← Fintype.sum_prod_type' (fun t j => sample t j (joint b n q))]
  have d (r : ZMod n × ZMod n) :
      sample r.1 r.2 (joint b n q) = ∑ p : Basis n q × Basis n q, f r.1 r.2 p.1 p.2 :=
    (Fintype.sum_prod_type' _).symm
  simp only [d]
  rw [sum_comm (f:=fun (r : ZMod n × ZMod n) (p : Basis n q × Basis n q) => f r.1 r.2 p.1 p.2)]
  exact sum_congr rfl fun p _ => (eq p.1 p.2).symm.trans (Fintype.sum_prod_type' _).symm

theorem twin_unit : ∑ x, ∑ y, Complex.normSq (joint b n q x y) = 1 := by
  rw [partition b e]
  simp only [first_prob _ b e,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast NeZero.ne n)

end ClockNetwork.Resonance
