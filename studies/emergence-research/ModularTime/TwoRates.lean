import ModularTime.Returns

/-! Actual unit vectors for the counterexample. The phase of the first
transition fixes a common rate. At π the signals are orthogonal. -/
namespace ModularTime.Returns
open Set Real Finset
open scoped ComplexConjugate
noncomputable section
variable {a s t : ℝ}

theorem modulus (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_neg (s : ℝ) : phase (-s) = conj (phase s) := by
  simp [phase,← Complex.exp_conj]

theorem neutral (s : ℝ) : conj (phase s) * phase s = 1 := by
  rw [Complex.conj_mul',modulus]
  norm_num

def vec (z : ℂ × ℂ) : Fin 3 → ℂ := ![1/2,z.1/2,(↑(√2):ℂ)*z.2/2]

def state (a t : ℝ) := vec (pair a t)

theorem unit (a t : ℝ) : (∑ j, conj (state a t j) * state a t j) = 1 := by
  have q : ((↑(√2):ℂ))^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [map_ofNat,Fin.sum_univ_three,state,vec,pair]
  linear_combination (1/4:ℂ)*(neutral t) + (1/2:ℂ)*(neutral (a*t)) +
    (conj (phase (a*t))*phase (a*t)/4)*q

theorem orthogonal (a : ℝ) :
    (∑ j, conj (state a π j) * state (a+1) π j) = 0 := by
  have p : phase ((a+1)*π) = -phase (a*π) := by
    rw [add_mul,one_mul,phase_add,show phase π = -1 from Complex.exp_pi_mul_I,mul_neg_one]
  have q : ((↑(√2):ℂ))^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [map_ofNat,Fin.sum_univ_three,state,vec,pair,p]
  linear_combination (1/4:ℂ)*(neutral π) - (1/2:ℂ)*(neutral (a*π)) -
    (conj (phase (a*π))*phase (a*π)/4)*q

theorem vec_inj : Function.Injective vec := by
  intro u v h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have p : (↑(√2):ℂ) ≠ 0 := by exact_mod_cast (show (√(2:ℝ)) ≠ 0 by positivity)
  simp [vec,div_eq_iff,p] at h1 h2
  exact Prod.ext h1 h2

theorem countable (a : ℝ) : (range (state a) ∩ range (state (a+1))).Countable := by
  apply ((few a).image vec).mono
  rintro _ ⟨⟨t,rfl⟩,⟨s,h⟩⟩
  exact ⟨pair a t,⟨mem_range_self _,⟨s,vec_inj h⟩⟩,rfl⟩

theorem dense_both (irr : Irrational a) (t : ℝ) :
    state a t ∈ closure (range (state a) ∩ range (state (a+1))) ∧
    state (a+1) t ∈ closure (range (state a) ∩ range (state (a+1))) := by
  have h : Continuous vec := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [vec] <;> fun_prop
  have k : vec '' (range (pair a) ∩ range (pair (a+1))) ⊆
      range (state a) ∩ range (state (a+1)) := by
    rintro _ ⟨_,⟨⟨x,rfl⟩,⟨y,hy⟩⟩,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨y,congrArg vec hy⟩⟩
  exact ⟨closure_mono k (mem_closure_image h.continuousAt (approach irr t).1),
    closure_mono k (mem_closure_image h.continuousAt (approach irr t).2)⟩

def angle := 2*π*√2

theorem coordinate (z : ℤ × ℤ) :
    pair (√2) (tick (√2) z) = (phase (angle*z.1),phase (angle*z.2)) := by
  have q : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  unfold pair tick angle
  rw [Prod.mk.injEq,period,period]
  refine ⟨⟨z.2,by ring⟩,⟨2*z.1,?_⟩⟩
  push_cast
  linear_combination (2*π*z.1)*q

end
end ModularTime.Returns
