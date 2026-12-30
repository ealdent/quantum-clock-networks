import ModularTime.Mirror
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Exact three-value solution on a three-dimensional input if one
unread sign leaves the input unchanged. -/
namespace ModularTime.Swap.Diagonal
open Real Finset
noncomputable section

theorem at_zero {l t r : ℝ} (h : Dual l t r) (c : ℝ) :
    let w := (1-l)*c/t
    ‖c‖^2 + part c w 0 =
      t * (‖c‖^2 + ‖w‖^2) + 2*l*inner ℝ c w + r*‖(0:ℝ)‖^2 := by
  intro w
  have p : 0 < t := by linarith [h.pos]
  apply le_antisymm (local_bound _ _ _ h)
  have g : ‖c‖^2 + 2*inner ℝ c w ≤ part c w 0 :=
    le_trans (le_abs_self _) (le_max_left _ _)
  apply le_trans _ (add_le_add (le_refl (‖c‖^2)) g)
  apply le_of_mul_le_mul_left _ p
  have q : w*t = (1-l)*c := div_mul_cancel₀ _ p.ne'
  simp only [Real.norm_eq_abs,sq_abs, norm_zero]
  change t * (t*(c^2+w^2)+2*l*(w*c)+r*0^2) ≤ t*(c^2+(c^2+2*(w*c)))
  linarith only [congrArg (fun z => z*c^2) h.square,
    congrArg (fun z => z^2) q,congrArg (fun z => z*(1-l)*c) q]

theorem at_pair {l t r : ℝ} (h : Dual l t r) (c x : ℝ) (a : r*x = c ∨ r*x = -c) :
    let w := -l*c/t
    ‖c‖^2 + part c w x =
      t * (‖c‖^2 + ‖w‖^2) + 2*l*inner ℝ c w + r*‖x‖^2 := by
  intro w
  have p : 0 < t := by linarith [h.pos]
  apply le_antisymm (local_bound _ _ _ h)
  have g : 2*r*x^2 ≤ part c w x := by
    apply le_trans _ (le_max_right _ _)
    change 2*r*x^2 ≤ |2*(x*c)|
    rcases a with a | a
    · exact le_trans (by rw [← a]; linarith : 2*r*x^2 ≤ 2*(x*c)) (le_abs_self _)
    · exact le_trans (by rw [← neg_eq_iff_eq_neg.mpr a]; linarith :
        2*r*x^2 ≤ -(2*(x*c))) (neg_le_abs _)
  apply le_trans _ (add_le_add (le_refl (‖c‖^2)) g)
  apply le_of_mul_le_mul_left _ p
  have q : w*t = -l*c := div_mul_cancel₀ _ p.ne'
  have j : r^2*x^2 = c^2 := by
    rw [← mul_pow]
    rcases a with a | a <;> rw [a]
    ring
  have e : (t+1-2*l)*c^2 = t*r*x^2 := by
    rw [← j]
    linarith only [congrArg (fun z => z*r*x^2) h.linear]
  simp only [Real.norm_eq_abs,sq_abs]
  change t * (t*(c^2+w^2)+2*l*(w*c)+r*x^2) ≤ t*(c^2+2*r*x^2)
  linarith only [congrArg (fun z => z*c^2) h.square, e,
    congrArg (fun z => z^2) q,congrArg (fun z => z*l*c) q]

abbrev H := EuclideanSpace ℝ (Fin 3)
def vec (a b d : ℝ) : H := WithLp.toLp 2 ![a,b,d]

theorem dot (a b c d e f : ℝ) :
    inner ℝ (vec a b c) (vec d e f) = a*d+b*e+c*f := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_three]
  ring

def read (i : Fin 3) : H →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem full (u v : H) :
    ∑ i, inner ℝ (read i u) (read i v) = inner ℝ u v := by
  rw [PiLp.inner_apply]; rfl

theorem sizes {l t r : ℝ} (h : Dual l t r)
    (eq : (1-l)*(t+1-2*l)^2 = t^2+l*(1-l)) :
    ∃ a b d : ℝ, a^2*(1-l) = 2*l*b^2 ∧ 2*d^2 = 1 ∧ r*d = b ∧
        a^2 + 2*b^2 + (((1-l)*a/t)^2 + 2*(-l*b/t)^2) = 1 := by
  have p : 0 < t := by linarith [h.pos]
  have n : 0 < 1-l := by linarith [h.hi]
  let d := √(1/2:ℝ)
  let b := r*d
  let a := √(2*l*b^2/(1-l))
  have hd : 2*d^2 = 1 := by unfold d; rw [sq_sqrt (by norm_num : (0:ℝ)≤1/2)]; norm_num
  have hb : 2*b^2 = r^2 := by unfold b; linarith only [congrArg (fun z => r^2*z) hd]
  have ha : a^2*(1-l) = 2*l*b^2 := by
    have hl : 0 < l := by linarith [h.lo]
    unfold a
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ n.ne']
  refine ⟨a,b,d,ha,hd,rfl,?_⟩
  have he : 2*b^2*(t^2+l*(1-l)) = (1-l)*t^2 := by
    rw [hb,← eq]
    linarith only [congrArg (fun z => (1-l)*z^2) h.linear]
  field_simp
  apply mul_left_cancel₀ n.ne'
  linear_combination (t^2+(1-l)^2) * ha + he

theorem achieved {l t r : ℝ} (h : Dual l t r)
    (eq : (1-l)*(t+1-2*l)^2 = t^2+l*(1-l)) :
    ∃ (x : H) (A B : H →ₗ[ℝ] H), Sign A ∧ Sign B ∧ A x = x ∧ ‖x‖ = 1 ∧
      tv A B x read = (t+r)/4 := by
  obtain ⟨a,b,d,ha,hd,hr,ht⟩ := sizes h eq
  let c := vec a b b
  let w := vec ((1-l)*a/t) (-l*b/t) (-l*b/t)
  let x := vec 0 d (-d)
  have unit : ‖x‖ = 1 := by
    have e : ‖x‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,dot]; linarith
    nlinarith only [e,norm_nonneg x]
  have p : 0 < ‖c‖^2 := by
    have e : 0 < b^2 := by
      rw [← hr,mul_pow]
      exact mul_pos (pow_pos h.ref 2) (by linarith)
    rw [← real_inner_self_eq_norm_sq,dot]
    linarith [sq_nonneg a]
  have mass : ‖c‖^2 + ‖w‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,dot,dot]
    linarith only [ht]
  have o : inner ℝ c w = 0 := by
    have q : 0 < t := by linarith [h.pos]
    rw [dot]
    field_simp
    linarith only [ha]
  obtain ⟨A,B,pa,pb,ax,ca,wa⟩ := realize c w x unit p mass o
    (by rw [dot]; ring) (by rw [dot]; ring)
  refine ⟨x,A,B,pa,pb,ax,unit,?_⟩
  have e (i : Fin 3) : ‖read i c‖^2 + part (read i c) (read i w) (read i x) =
      t*(‖read i c‖^2 + ‖read i w‖^2) + 2*l*inner ℝ (read i c) (read i w) + r*‖read i x‖^2 := by
    fin_cases i
    · exact at_zero h a
    · exact at_pair h b d (Or.inl hr)
    · exact at_pair h b (-d) (Or.inr (by rw [mul_neg,hr]))
  have n (v : H) : ∑ i, ‖read i v‖^2 = ‖v‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using full v v
  unfold tv
  simp_rw [total A B x ax, ca, wa, e]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    full, o, n, unit, sum_add_distrib,n,n,mass]
  ring

end
end ModularTime.Swap.Diagonal
