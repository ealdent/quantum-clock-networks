import OrderTensorBase

/-! # Exact mixed jets after removing the first two phase terms

At a common stationary zero of all the phase coefficients the second
variation of the exponential is linear in the phase. This statement holds
for arbitrary smooth directions and involves no infinite differentiation. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open Finset

private def response (A : ℕ → Integrated) (v w : Fields J) (i : ℕ) : ℂ :=
  (region.calculus.pair (hessianAt background (A i) v) w : ℂ)

private def responseAt (A : ℕ → Integrated) (v w : Fields J) : ℕ → ℂ
  | 0 => 0
  | n + 1 => Complex.I * response A v w n

private theorem exp_coeff (A : ℕ → Integrated)
    (hz : ∀ i, (A i).val background = 0) (hd : ∀ i, momentumAt background (A i) = 0)
    (v w : Fields J) (n : ℕ) :
    HJ.Jet (HJExp.wave M seed A n).val v w (b0 n) (responseAt A v w n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [HJExp.wave_zero,show seed.val = fun _ => 1 from funext seed_apply]
      exact HJ.Jet.const 1 v w
    | succ n =>
      let F (i : ℕ × ℕ) := ((i.1:ℂ)+1) • M (A i.1) (HJExp.wave M seed A i.2)
      let D (i : ℕ × ℕ) := ((i.1:ℂ)+1) * (response A v w i.1 * b0 i.2)
      have hF : HJ.Jet (∑ i ∈ antidiagonal n, F i : Wave).val v w 0
          (∑ i ∈ antidiagonal n, D i) := by
        refine HJ.Jet.wave_sum _ F _ _ D fun i hi => ?_
        have he := mem_antidiagonal.mp hi
        have hp := HJ.Jet.local_jet (A i.1) (hz _) (hd _) v w
        have h := (hp.mul (ih i.2 (by omega))).scale ((i.1:ℂ)+1)
        have e : (M (A i.1) (HJExp.wave M seed A i.2)).val =
            fun z => ((A i.1).val z : ℂ) * (HJExp.wave M seed A i.2).val z :=
          funext (M_apply _ _)
        simp only [zero_mul,mul_zero,add_zero] at h
        unfold F
        rw [Submodule.coe_smul_of_tower,e]
        exact h
      have he : (∑ i ∈ antidiagonal n, D i) = ((n:ℂ)+1) * response A v w n := by
        rw [sum_eq_single (n,0)]
        · simp [D,b0]
        · rintro ⟨i,j⟩ hj hne
          have e : i+j = n := mem_antidiagonal.mp hj
          have h₀ : j ≠ 0 := by intro hz; apply hne; exact Prod.ext (by omega) hz
          simp only [D,b0,if_neg h₀,mul_zero]
        · simp
      rw [he] at hF
      have step : ((n:ℂ)+1) • HJExp.wave M seed A (n+1) =
          Complex.I • (∑ i ∈ antidiagonal n, F i) := HJExp.wave_step M seed A n
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h := hF.scale (((n:ℂ)+1)⁻¹ * Complex.I)
      rw [mul_zero,mul_assoc,mul_left_comm,inv_mul_cancel_left₀ hn] at h
      rw [← inv_smul_smul₀ hn (HJExp.wave M seed A (n+1)),step,smul_smul]
      exact h

theorem packet_jet (c : ℝ) (v w : Fields J) (n : ℕ) :
    HJ.Jet (packet c (n+1)).val v w 0
      (Complex.I * (region.calculus.pair (hessianAt background (tail c n) v) w : ℂ)) := by
  have hz (i : ℕ) : (tail c i).val background = 0 := by
    unfold tail
    split
    · exact correction_zero _ _
    · rfl
  have hd (i : ℕ) : momentumAt background (tail c i) = 0 := by
    unfold tail
    split
    · exact stationary _ _
    · exact map_zero _
  exact exp_coeff (tail c) hz hd v w (n+1)

theorem packet_odd (c : ℝ) (v w : Fields J) (j : ℕ) :
    secondAt (packet c (2*j+1)).val v w = secondAt (HJ.state c (j+2)) v w := by
  have h : HJ.Jet (HJ.amplitude c (j+2)).val v w 0
      (Complex.I * (region.calculus.pair (hessianAt background (correction c (j+1)) v) w : ℂ)) :=
    exp_coeff (correction c) (correction_zero c) (stationary c) v w (j+2)
  rw [(packet_jet c v w (2*j)).second_value,tail_even]
  exact (HJ.factor_jet c h).second_value.symm

theorem packet_even (c : ℝ) (v w : Fields J) (j : ℕ) :
    secondAt (packet c (2*j+2)).val v w = 0 := by
  rw [(packet_jet c v w (2*j+1)).second_value,tail_odd,map_zero,LinearMap.zero_apply,
    map_zero,LinearMap.zero_apply,Complex.ofReal_zero,mul_zero]

#print axioms packet_jet
#print axioms packet_odd
#print axioms packet_even
end ADM.Quantum.Response.Order.TensorSeries
