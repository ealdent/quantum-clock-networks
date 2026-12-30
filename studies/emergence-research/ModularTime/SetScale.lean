import ModularTime.HalfChart

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

def node (a t : ℝ) := cayley (regulated a t)
variable {a b : ℝ} {z w : ℂ}

theorem represent (x : ‖z‖ < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z = node b (cayley z).im := by
  let r := (cayley z).re
  have h : 0 < r := positive_chart x
  let b := 2*r/(1+2*r)
  have v : 0 < 1+2*r := by positivity
  have m : b < 1 := (div_lt_one v).mpr (by linarith)
  refine ⟨b,by unfold b; positivity,m,?_⟩
  have t : b/(2*(1-b)) = r := by
    have q := sub_pos.mpr m
    rw [div_eq_iff (by positivity)]
    unfold b
    field_simp
    ring
  have y := congrArg Complex.ofReal t
  push_cast at y
  rw [node,regulated,y,Complex.re_add_im,turn_twice (plus_one x)]

theorem overlap_eq (x : ‖z‖ < 1) (y : ‖w‖ < 1) :
    conj (coeff z)*(coeff w*(1/(1-conj z*w))) = 1/(conj (cayley z)+cayley w) := by
  have j := plus_bar x
  have k := plus_one y
  have t := separated (member.mpr x.le) y
  have p : conj (cayley z)+cayley w = 2*(1-conj z*w)/((1+conj z)*(1+w)) := by
    rw [cayley,cayley,map_div₀,map_sub,map_add,map_one]
    field_simp
    ring
  rw [p,coeff,coeff,map_div₀,map_add,map_one,Complex.conj_ofReal,← mul_assoc,div_mul_div_comm,
    ← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  push_cast
  field_simp

theorem aligned (p : 0 < a) (q : a < 1) (m : 0 < b) (n : b < 1) (t : ℝ) :
    1+1/(conj (regulated a t)+regulated b t) = ↑((2-a-b)/(a+b-2*a*b)) := by
  have s : 0 < a+b-2*a*b := by
    linarith [mul_pos p (sub_pos.mpr n),mul_pos m (sub_pos.mpr q)]
  have l : 0 < a/(2*(1-a))+b/(2*(1-b)) :=
    add_pos (div_pos p (mul_pos (by norm_num) (sub_pos.mpr q)))
      (div_pos m (mul_pos (by norm_num) (sub_pos.mpr n)))
  have d : (2-a-b)/(a+b-2*a*b) = 1+1/(a/(2*(1-a))+b/(2*(1-b))) := by
    have j := sub_pos.mpr q
    have k := sub_pos.mpr n
    field_simp
    ring
  rw [d,regulated,regulated,map_add,map_div₀,map_mul,map_sub,map_mul,map_ofNat,
    map_one,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

end ModularTime.Comparison.Noise
end
