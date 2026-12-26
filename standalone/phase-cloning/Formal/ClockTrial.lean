import Formal.ClockEnergySplit

/-!
A phase depending only on the particle site and supported on the
valid records pays kinetic energy only on the all-blank subspace.
The same formulas apply to a perturbation of the stationary state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open scoped ComplexConjugate

variable [Fintype V] [Fintype B] (f : Policy G B)

def centered (u : State G B → ℂ) : Prop := ∑ a : Good f, u a.val = 0

def lift (w : V → ℂ) (a : State G B) := if Valid f a.1 a.2 then w a.1 else 0

omit [Fintype V] [Fintype B] in
theorem lift_on (w : V → ℂ) (a : Good f) : lift f w a.val = w a.val.1 := if_pos a.property

theorem overlap (u : State G B → ℂ) (c : ℂ) :
    ∑ a, conj (flat f c a) * u a = conj c * (∑ a : Good f, u a.val) := by
  rw [mul_sum,← sum_good f (fun a => conj c * u a)]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp_all [flat]

theorem centered_iff [Nonempty V] (u : State G B → ℂ) :
    centered f u ↔ ∑ a, conj (ground f a) * u a = 0 := by
  have k : level f ≠ 0 := by
    rw [Ne,← Complex.normSq_eq_zero,level_sq]
    exact one_div_ne_zero (by exact_mod_cast (count_pos _).ne')
  rw [ground,overlap,mul_eq_zero,or_iff_right (by rwa [map_eq_zero])]
  rfl

theorem lift_weight (w : V → ℂ) :
    weight (lift f w) = ∑ a : Good f, Complex.normSq (w a.val.1) := by
  simp only [weight,lift,apply_ite Complex.normSq,map_zero]
  exact sum_good f (fun a => Complex.normSq (w a.1))

omit [Fintype B] in
theorem lift_edge (track : Track G) (w : V → ℂ) (a b : State G B) :
    Laplacian.edge (Link f) (lift f w) a b =
    if a.2 = blank G B ∧ b.2 = blank G B then Laplacian.edge G.Adj w a.1 b.1 else 0 := by
  by_cases z : a.2 = blank G B ∧ b.2 = blank G B
  · obtain ⟨i,x⟩ := a; obtain ⟨j,y⟩ := b
    change x = blank G B ∧ y = blank G B at z
    rcases z with ⟨rfl,rfl⟩
    by_cases h : i = j
    · subst j; simp [Laplacian.edge]
    simp [Laplacian.edge,lift,valid_blank,link_blank f i j h]
  rw [if_neg z,Laplacian.edge]
  split
  next l =>
    by_cases v : Valid f a.1 a.2
    · have e : a.1 = b.1 := by
        rcases l with ⟨d,_⟩ | ⟨r,_,p,_⟩
        · exact d
        have e := v.unbound track p
        exact (z ⟨e,r.symm.trans e⟩).elim
      rw [lift,lift,if_pos v,if_pos (l.preserves v),e,sub_self,map_zero]
    rw [lift,lift,if_neg v,if_neg (mt l.iff_valid.mpr v),sub_self,map_zero]
  rfl

theorem lift_energy (track : Track G) (w : V → ℂ) :
    energy f (lift f w) = (∑ i, ∑ j, Laplacian.edge G.Adj w i j)/2 := by
  have z (a) : penalty f a * Complex.normSq (lift f w a) = 0 := by
    by_cases v : Valid f a.1 a.2
    · rw [(penalty_zero ..).mpr v,zero_mul]
    simp [lift,v]
  simp only [energy,Laplacian.energy,z,sum_const_zero,zero_add,lift_edge f track,
    Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (blank G B) (mem_univ _) (fun x _ e => by simp [e])]
  rw [sum_eq_single_of_mem (blank G B) (mem_univ _) (fun x _ e => by simp [e])]
  simp

theorem center_bound (u : State G B → ℂ) (h : centered f u) (c : ℂ) :
    weight u ≤ errors f u + ∑ a : Good f, Complex.normSq (u a.val - c) := by
  have low : weight u ≤ errors f u + ∑ a : Good f, Complex.normSq (u a.val) := by
    rw [← sum_good f (fun a => Complex.normSq (u a)),weight,errors,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    split
    next v => rw [(penalty_zero ..).mpr v,zero_mul,zero_add]
    next v =>
      rw [add_zero]
      exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (penalty_one f a v)
  refine low.trans (add_le_add_left ?_ _)
  simp only [Complex.normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← Complex.re_sum,← sum_mul,show ∑ a : Good f, u a.val = 0 from h,
    zero_mul,Complex.zero_re,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

omit [Fintype V] [Fintype B] [DecidableEq V] in
theorem split_sq (a b : ℂ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Complex.normSq (a+b) ≤ (r+s) * (Complex.normSq a / r + Complex.normSq b / s) := by
  have k := Complex.normSq_nonneg ((s:ℂ)*a - (r:ℂ)*b)
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_ofReal,map_mul,Complex.conj_ofReal,mul_assoc (s:ℂ),mul_left_comm a,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at k
  rw [Complex.normSq_add]
  field_simp
  linarith

end ClockNetwork.Token
