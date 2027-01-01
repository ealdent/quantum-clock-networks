import SliceContinuousDominanceStein

/-! # Positive solution and order reflection for the Lyapunov equation -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (Op E) where

private theorem cayley (h₀ : 0 < a) (h₁ : a ≤ 1)
    (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a 1) :
    ∃ R : Op E, IsSelfAdjoint R ∧ (1+A)*R = 1 ∧ R*(1+A) = 1 ∧ ‖R+R-1‖ < 1 := by
  let r (t : ℝ) := (1+t)⁻¹
  let R := cfc r A
  have hpos (t : ℝ) (ht : t ∈ spectrum ℝ A) : 0 < 1+t :=
    add_pos one_pos (h₀.trans_le (hs ht).1)
  have hc : ContinuousOn r (spectrum ℝ A) :=
    ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t : ℝ => 1+t) (spectrum ℝ A))
      fun t ht => (hpos t ht).ne'
  have hr : IsSelfAdjoint R := IsSelfAdjoint.cfc
  have he : (1+A)*R = 1 := by
    have e : cfc (fun t => (1+t)*r t) A = 1 := by
      refine Eq.trans ?_ (cfc_const_one ℝ A ha)
      apply cfc_congr
      exact fun t ht => mul_inv_cancel₀ (hpos t ht).ne'
    rw [cfc_mul (fun t => 1+t) r A (by fun_prop) hc,
      cfc_add A _ _ (by fun_prop) (by fun_prop),cfc_const_one ℝ A ha,cfc_id' ℝ A ha] at e
    exact e
  have he' : R*(1+A) = 1 := by
    simpa only [star_mul,star_add,star_one,ha.star_eq,hr.star_eq] using congrArg star he
  have hn : ‖R‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t ht => ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos t ht).le)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (h₀.le.trans (hs ht).1))
  have hx : ‖1-A‖ ≤ 1-a := by
    have h : cfc (fun t : ℝ => 1-t) A = 1-A := by
      rw [cfc_sub _ _ A (by fun_prop) (by fun_prop),cfc_const_one ℝ A ha,cfc_id' ℝ A ha]
    rw [← h]
    refine norm_cfc_le (sub_nonneg.mpr h₁) fun t ht => ?_
    change ‖1-t‖ ≤ 1-a
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hs ht).2)]
    exact sub_le_sub le_rfl (hs ht).1
  refine ⟨R,hr,he,he',?_⟩
  have ht : R+R-1 = (1-A)*R := by
    rw [sub_mul,one_mul]
    rw [add_mul,one_mul] at he
    calc
      R+R-1 = R+R-(R+A*R) := by rw [he]
      _ = _ := by abel
  rw [ht]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)).trans_lt
    (hx.trans_lt (sub_lt_self _ h₀))

omit [CompleteSpace E] in
private theorem transformed {R : Op E} (hl : (1+A)*R = 1) (hr : R*(1+A) = 1)
    (Y : Op E) :
    Y-(R+R-1)*Y*(R+R-1) = R*(A*Y+Y*A)*R + R*(A*Y+Y*A)*R := by
  rw [add_mul,one_mul,add_comm] at hl
  rw [mul_add,mul_one,add_comm] at hr
  have he : R*(A*Y+Y*A)*R = (1-R)*Y*R + R*Y*(1-R) := by
    rw [mul_add,add_mul,← mul_assoc R A,eq_sub_of_add_eq hr,← mul_assoc R Y A,
      mul_assoc (R*Y) A,eq_sub_of_add_eq hl]
  rw [he]
  simp only [add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one,mul_assoc]
  abel

/-- Positive data give a positive solution, without any commutation
assumption between A and B. -/
theorem solve (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (hb : Pos B) :
    ∃ Y : Op E, Pos Y ∧ A*Y + Y*A = B := by
  obtain ⟨R,hr,hl,hr',hn⟩ := cayley h₀ h₁ ha hs
  have hp := hb.sandwich hr
  obtain ⟨Y,hy,he⟩ := stein ((hr.add hr).sub (IsSelfAdjoint.one _)) hn (hp.add hp)
  rw [transformed hl hr',← two_smul ℝ,← two_smul ℝ,smul_right_inj (by norm_num : (2:ℝ) ≠ 0)] at he
  have hh := congrArg (fun Z : Op E => (1+A) * Z * (1+A)) he
  dsimp only at hh
  rw [← mul_assoc (1+A),← mul_assoc (1+A),hl,one_mul,mul_assoc,hr',mul_one,
    ← mul_assoc (1+A),← mul_assoc (1+A),hl,one_mul,mul_assoc,hr',mul_one] at hh
  exact ⟨Y,hy,hh⟩

/-- Positivity of AY+YA suffices for positivity of Y. -/
theorem reflect (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (hb : Pos (A*Y + Y*A)) : Pos Y := by
  obtain ⟨R,hr,hl,hr',hn⟩ := cayley h₀ h₁ ha hs
  have hp := hb.sandwich hr
  obtain ⟨Z,hz,he⟩ := stein ((hr.add hr).sub (IsSelfAdjoint.one _)) hn (hp.add hp)
  rwa [stein_unique hn ((transformed hl hr' Y).trans he.symm)]

#print axioms solve
#print axioms reflect
end ADM.Slice.Dominance
