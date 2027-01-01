import JetWardProfiles

/-! # Profile-level form of the finite jet theorem -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 995000

variable {ι : Type} [DecidableEq ι]

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {o : ι} {n : ℕ}

theorem bound_layer (J : Tensor ι →ₗ[ℝ] E) (hk : Bound o n (fun f => J (pure f))) :
    (slots o).layer n ≤ LinearMap.ker J := by
  intro x hx
  change (slots o).Level n x at hx
  rw [LinearMap.mem_ker]
  induction hx generalizing J with
  | base x =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      change J (r • pure f) = 0
      rw [map_smul,show J (pure f) = 0 from hk f,smul_zero]
    | add x y ih ik => rw [map_add,ih,ik,add_zero]
  | zero n => exact map_zero _
  | add _ _ ih ik => rw [map_add,ih J hk,ik J hk,add_zero]
  | smul _ _ ih => rw [map_smul,ih J hk,smul_zero]
  | @jump n x i t g _ ih =>
    have e : (fun f => (J.comp ((slots o).gap i t)) (pure f)) =
        slide o i t (fun f => J (pure f)) := by
      funext f
      rw [LinearMap.comp_apply,slide_pure,slide,map_sub]
      rfl
    exact ih (J.comp ((slots o).gap i t)) (e.symm ▸ hk i t g)

theorem Bound.map {F : Type*} [AddCommGroup F] [Module ℝ F] {T : (ι → R) → E}
    (h : Bound o n T) (J : E →ₗ[ℝ] F) : Bound o n (fun f => J (T f)) := by
  induction n generalizing T with
  | zero => intro f; change J (T f) = 0; rw [show T f = 0 from h f,map_zero]
  | succ n ih =>
    intro i t ht
    have e : slide o i t (fun f => J (T f)) = (fun f => J (slide o i t T f)) := by
      funext f
      rw [slide,slide,map_sub]
    rw [e]
    exact ih (h i t ht)

variable [Fintype ι]

theorem lift_response (o : ι) (w : ι → ℝ) (h : R) (T : Family ι E) (f : ι → R) :
    PiTensorProduct.lift T ((slots o).action w h (pure f)) = response w h T f := by
  rw [slot_action,response,response,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => PiTensorProduct.lift.tprod _)

end

variable [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Skew (w : ι → ℝ) (T : (ι → R) → E) :=
  ∀ h, Trig h → ∀ f g, ⟪response w h T f,T g⟫_ℝ + ⟪T f,response w h T g⟫_ℝ = 0

theorem invariant (o : ι) (w : ι → ℝ) (T : Family ι E) (he : Skew w T) :
    (slots o).Invariant w (PiTensorProduct.lift T) := by
  intro h hh x y
  induction x using PiTensorProduct.induction_on with
  | add x z ih ik =>
    rw [map_add,map_add,map_add,inner_add_left,inner_add_left]
    linear_combination ih + ik
  | smul_tprod r f =>
    rw [map_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,
      ← mul_add,PiTensorProduct.lift.tprod]
    change r * (⟪PiTensorProduct.lift T ((slots o).action w h (pure f)),_⟫_ℝ + _) = 0
    rw [lift_response]
    induction y using PiTensorProduct.induction_on with
    | add y z ih ik =>
      rw [map_add,map_add,map_add,inner_add_right,inner_add_right]
      linear_combination ih + ik
    | smul_tprod v g =>
      rw [map_smul,map_smul,map_smul,real_inner_smul_right,real_inner_smul_right,
        ← mul_add,PiTensorProduct.lift.tprod]
      change r * (v * (⟪response w h T f,T g⟫_ℝ +
        ⟪T f,PiTensorProduct.lift T ((slots o).action w h (pure g))⟫_ℝ)) = 0
      rw [lift_response,he h hh,mul_zero,mul_zero]

/-- Finite order on one spatial circle and total test weight greater
than one suffice for algebraic vanishing in a positive realization. -/
theorem vanish (o : ι) (w : ι → ℝ) (T : Family ι E) (hw : 1 < ∑ i, w i)
    {n : ℕ} (hk : Bound o n T) (he : Skew w T) : T = 0 := by
  apply PiTensorProduct.lift.injective
  rw [map_zero]
  have hb : Bound o n (fun f => PiTensorProduct.lift T (pure f)) := by
    simpa only [pure,PiTensorProduct.lift.tprod] using hk
  exact (slots o).vanish w hw (bound_layer _ hb) (invariant o w T he)

theorem half (o : ι) (T : Family ι E) (hι : 3 ≤ Fintype.card ι)
    {n : ℕ} (hk : Bound o n T) (he : Skew (fun _ => 1/2) T) : T = 0 := by
  apply vanish o (fun _ => 1/2) T _ hk he
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  linarith

#print axioms bound_layer
#print axioms Bound.map
#print axioms invariant
#print axioms vanish
#print axioms half
end ADM.Quantum.JetWard
