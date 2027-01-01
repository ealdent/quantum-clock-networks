import ClockFlow.PhaseFrame
import ClockFlow.PhaseEntropy

/-! Every concrete proper tensor factor meets the bounds for the
finite cube test, irrespective of the position of the tensor factor. -/
noncomputable section
namespace ClockFlow.PhaseOrbit.Basis
open scoped ComplexConjugate
open Finset
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] (T : Basis I A B)

def panel (u v : Cell I) : ℂ :=
  (∑ p, T.v p u * conj (T.v p v)) / Fintype.card I

theorem herm (u v : Cell I) : T.panel u v = conj (T.panel v u) := by
  simp [panel,map_sum,mul_comm]

theorem diag (u : Cell I) :
    T.panel u u = (↑(T.part u / (Fintype.card I:ℝ)) : ℂ) := by
  simp [panel,part,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem power (u : Cell I) :
    row T.panel u = T.part u / ((Fintype.card I:ℝ)*Fintype.card A) := by
  have h := squares T.v _ T.orth (fun p => conj (T.v p u))
  unfold row
  calc
    _ = (∑ v, ‖∑ p, conj (T.v p u)*T.v p v‖^2) / (Fintype.card I:ℝ)^2 := by
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [T.herm,RCLike.norm_conj,panel,norm_div,Complex.norm_natCast,div_pow]
      simp only [mul_comm (conj _)]
    _ = _ := by
      rw [h,T.dim]
      simp only [RCLike.norm_conj, Nat.cast_mul,part]
      by_cases z : Fintype.card B = 0
      · simp [z]
      by_cases a : Fintype.card A = 0
      · simp [a]
      field_simp

omit [DecidableEq A] [DecidableEq B] in
theorem positive (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (dim : Fintype.card I = Fintype.card A * Fintype.card B) :
    0 < (Fintype.card I:ℝ) ∧ 0 < (Fintype.card A:ℝ) := by
  rw [dim]
  have y : 0 < Fintype.card A := by omega
  have z : 0 < Fintype.card B := by omega
  constructor <;> positivity

theorem row_sum (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (i : I) : ∑ j, row T.panel (i,j) = 1 / (Fintype.card I:ℝ) := by
  obtain ⟨p,q⟩ := positive a b T.dim
  simp only [T.power,← sum_div,T.part_row]
  field_simp

theorem col_sum (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (j : I) : ∑ i, row T.panel (i,j) = 1 / (Fintype.card I:ℝ) := by
  obtain ⟨p,q⟩ := positive a b T.dim
  simp only [T.power,← sum_div,T.part_col]
  field_simp

variable [DecidableEq I]

theorem spread (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) : Spread T.panel := by
  obtain ⟨p,q⟩ := positive a b T.dim
  have u : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast a
  have w : (Fintype.card A:ℝ) * 2 ≤ Fintype.card I := by
    exact_mod_cast T.dim ▸ Nat.mul_le_mul_left (Fintype.card A) b
  constructor
  · intro i j
    rw [T.herm,RCLike.norm_conj]
  · rw [Fintype.sum_prod_type]
    simp only [T.row_sum a b,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  · rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq,mem_univ,if_true,T.power,← sum_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have t := sum_le_sum (s := univ) (fun i _ => T.part_bound i i)
    simp at t
    nlinarith only [t,mul_le_mul_of_nonneg_left u p.le]
  · rintro ⟨i,j⟩
    rw [T.diag,Complex.norm_real,Real.norm_eq_abs,sq_abs,T.power]
    have h : 0 ≤ T.part (i,j) := sum_nonneg fun _ _ => sq_nonneg _
    have e := T.part_bound i j
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left w h,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h e) (show 0 ≤ 2*(Fintype.card A:ℝ) by positivity)]
  · intro i
    simp only [tag,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,Fintype.sum_prod_type]
    rw [sum_comm (f := fun x y => if i=x then row T.panel (x,y) else 0)]
    simp [T.row_sum a b,T.col_sum a b]
    exact le_of_eq (by ring)

theorem lower [Nonempty I] {S : Type*} [Fintype S] {e : ℝ}
    (M : S → Basis I A B) (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (tight : e ≤ 1/4)
    (cover : ∀ x, ∃ s, 1-e ≤ score T.panel (M s).panel x) :
    Real.exp (Fintype.card I*(1/4-e)^2/64) ≤ Fintype.card S :=
  exponential (T.spread a b) (fun s => (M s).spread a b) tight cover

end ClockFlow.PhaseOrbit.Basis
