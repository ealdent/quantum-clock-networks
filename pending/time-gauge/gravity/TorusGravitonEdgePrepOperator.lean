import TorusGravitonEdgeBase

/-! # Adding a finite phase state at an empty pair of modes -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {x : ↥neutral} {z : ℂ}

def pairWeight (z : ℂ) (N n : ℕ) : ℂ := z^n / (Real.sqrt ((N:ℝ)+1) : ℂ)

theorem pairWeight_product (z : ℂ) (N n m : ℕ) :
    conj (pairWeight z N n) * pairWeight z N m =
      conj z^n * z^m / ((N:ℂ)+1) := by
  rw [pairWeight,pairWeight,map_div₀,map_pow,Complex.conj_ofReal,div_mul_div_comm,
    ← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_one]

theorem unit_phase_product (hz : ‖z‖ = 1) (n : ℕ) : conj z^n * z^n = 1 := by
  rw [← mul_pow,Complex.conj_mul',hz]
  simp

/-- The equal-occupation column acts on the physical space, with spectators unchanged. -/
def prepareAt (i : Site) (z : ℂ) (N : ℕ) (x : ↥neutral) : ↥neutral :=
  ∑ n ∈ Finset.range (N+1), pairWeight z N n • restricted i n 0 x

theorem prepareAt_row (hx : restricted i 0 0 x = x) (z : ℂ) (N n : ℕ) :
    restricted i 0 n (prepareAt i z N x) =
      if n ≤ N then pairWeight z N n • x else 0 := by
  have he (m : ℕ) : restricted i 0 n (pairWeight z N m • restricted i m 0 x) =
      if n = m then pairWeight z N m • x else 0 := by
    rw [map_smul,← ContinuousLinearMap.mul_apply,restricted_mul]
    split <;> simp [hx]
  simp only [prepareAt,map_sum,he,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

/-- Only the first input needs to be empty at the new site. -/
theorem prepareAt_inner (hx : restricted i 0 0 x = x) (hz : ‖z‖ = 1)
    (N : ℕ) (y : ↥neutral) :
    ⟪prepareAt i z N x,prepareAt i z N y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have he (n : ℕ) (hn : n ∈ Finset.range (N+1)) :
      ⟪prepareAt i z N x,pairWeight z N n • restricted i n 0 y⟫_ℂ =
        1 / ((N:ℂ)+1) * ⟪x,y⟫_ℂ := by
    rw [inner_smul_right,← ContinuousLinearMap.adjoint_inner_left,restricted_adjoint,
      prepareAt_row hx,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hn)),
      inner_smul_left,← mul_assoc,mul_comm (pairWeight z N n),pairWeight_product,
      unit_phase_product hz]
  have hd : (N:ℂ)+1 ≠ 0 := by exact_mod_cast (show N+1 ≠ 0 by omega)
  conv_lhs =>
    rhs
    unfold prepareAt
  rw [inner_sum,Finset.sum_congr rfl he,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,
    mul_one_div_cancel hd,one_mul]

theorem prepareAt_unit (hx : restricted i 0 0 x = x) (hu : ‖x‖ = 1)
    (hz : ‖z‖ = 1) (N : ℕ) : ‖prepareAt i z N x‖ = 1 := by
  have he := congrArg Complex.re (prepareAt_inner hx hz N x)
  have hs (y : ↥neutral) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) y
  rw [hs,hs,hu] at he
  nlinarith only [he,norm_nonneg (prepareAt i z N x)]

theorem prepareAt_other (h : i ≠ j) (hx : restricted i 0 0 x = x)
    (hz : ‖z‖ = 1) (N n m : ℕ) :
    unitEntry j (prepareAt i z N x).val n m = unitEntry j x.val n m := by
  have he : restricted j n m (prepareAt i z N x) =
      prepareAt i z N (restricted j n m x) := by
    rw [prepareAt,prepareAt,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul,← ContinuousLinearMap.mul_apply,(restricted_commute h.symm n m a 0).eq,
      ContinuousLinearMap.mul_apply]
  rw [← restricted_entry,he,prepareAt_inner hx hz,restricted_entry]

theorem prepareAt_table (hx : restricted i 0 0 x = x) (hu : ‖x‖ = 1)
    (z : ℂ) (N n m : ℕ) :
    unitEntry i (prepareAt i z N x).val n m =
      if n ≤ N ∧ m ≤ N then conj z^n * z^m / ((N:ℂ)+1) else 0 := by
  have he (y : ↥neutral) :
      unitEntry i y.val n m = ⟪restricted i 0 n y,restricted i 0 m y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply,
      restricted_adjoint,restricted_mul,if_pos rfl,restricted_entry]
  rw [he,prepareAt_row hx,prepareAt_row hx]
  by_cases hn : n ≤ N
  · by_cases hm : m ≤ N
    · rw [if_pos hn,if_pos hm,if_pos ⟨hn,hm⟩,inner_smul_left,inner_smul_right,
        inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow,mul_one,pairWeight_product]
    simp [hm]
  simp [hn]

#print axioms prepareAt_row
#print axioms prepareAt_inner
#print axioms prepareAt_unit
#print axioms prepareAt_other
#print axioms prepareAt_table

end ADM.Quantum.Osgood.Pair.Edge
