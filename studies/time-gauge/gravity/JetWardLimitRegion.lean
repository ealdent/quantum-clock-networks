import JetWardLimitExact

/-!
# Covariance localized to a common patch

Keep arguments supported where a smooth multiplier q equals one. A
spectator in the zero set of q is invisible to every field q • X.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000

/-- If f vanishes away from a zero set then so does its derivative. -/
theorem kill_d {q f : R} (h : q*f = 0) : q*d f = 0 := by
  have e := congrArg d h
  rw [d_mul,map_zero] at e
  have t : q * (q * d f) = 0 := by
    rw [eq_neg_of_add_eq_zero_right e,show -(d q * f) = (- d q) * f by ring,
      mul_left_comm q (-d q),h,mul_zero]
  apply eval_ext
  intro x
  rw [map_mul,map_zero]
  have H := congrArg (eval x) t
  rw [map_mul,map_mul,map_zero] at H
  rcases mul_eq_zero.mp H with h|h
  · rw [h,zero_mul]
  · exact h

theorem kill_dual {q f : R} (h : q*f = 0) : d q*f = 0 := by
  rw [mul_comm]
  exact kill_d ((mul_comm _ _).trans h)

theorem fix_d {q f : R} (h : q*f = f) : q*d f = d f := by
  have he := kill_d (q:=q-1) (f:=f) (by rw [sub_mul,h,one_mul,sub_self])
  rwa [sub_mul,one_mul,sub_eq_zero] at he

theorem local_rho_zero {q f : R} (h : q*f = 0) (u : R) : Stage.rho (u*q) f = 0 := by
  have hm : u*q*f=0 := by rw [mul_assoc,h,mul_zero]
  rw [Stage.rho,kill_dual hm,smul_zero,add_zero,mul_assoc,kill_d h,mul_zero]

theorem local_rho {q f : R} (h : q*f = f) (u : R) : Stage.rho (u*q) f = Stage.rho u f := by
  have hz := local_rho_zero (q:=q-1) (f:=f) (by rw [sub_mul,h,one_mul,sub_self]) u
  rw [mul_sub,mul_one,Stage.rho,sub_mul,map_sub,sub_mul,smul_sub] at hz
  simp only [Stage.rho]
  exact sub_eq_zero.mp (by rw [add_sub_add_comm]; exact hz)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

inductive InPatch (q : R) : Tensor ι → Prop
  | tensor (f : ι → R) (h : ∀ i, q*f i = f i) : InPatch q (pure f)
  | zero : InPatch q 0
  | add {x y} : InPatch q x → InPatch q y → InPatch q (x+y)
  | smul (r : ℝ) {x} : InPatch q x → InPatch q (r • x)

def patch (q : R) : Submodule ℝ (Tensor ι) where
  carrier := {x | InPatch q x}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

namespace InPatch
variable {q : R} {x : Tensor ι} (hx : InPatch q x)
include hx

omit [Fintype ι] in
theorem coef (o i : ι) (a : R) : InPatch q ((slots o).m i a x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ik => rw [map_add]; exact .add ih ik
  | smul r _ ih => rw [map_smul]; exact .smul r ih
  | tensor f h =>
    change InPatch q (JetWard.coef i a (pure f))
    rw [coef_pure]
    apply InPatch.tensor
    intro j
    by_cases he : j = i
    · rw [he,Function.update_self,mul_left_comm,h i]
    · rw [Function.update_of_ne he,h j]

omit [Fintype ι] in
theorem differentiate (o i : ι) : InPatch q ((slots o).p i x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ik => rw [map_add]; exact .add ih ik
  | smul r _ ih => rw [map_smul]; exact .smul r ih
  | tensor f h =>
    change InPatch q (atSlot i d (pure f))
    rw [slot_pure]
    apply InPatch.tensor
    intro j
    by_cases he : j = i
    · rw [he,Function.update_self,fix_d (h i)]
    · rw [Function.update_of_ne he,h j]

theorem total (o : ι) : InPatch q ((slots o).total x) := by
  rw [Slots.total_apply]
  exact (patch (ι:=ι) q).sum_mem fun i _ => hx.differentiate o i

theorem action (o : ι) (w : ι → ℝ) (u : R) : InPatch q ((slots o).action w u x) := by
  rw [Slots.action_apply]
  exact (patch (ι:=ι) q).sum_mem fun i _ => InPatch.add ((hx.differentiate o i).coef o i u)
    (.smul _ (hx.coef o i (d u)))

theorem error (o : ι) (w : ι → ℝ) (n : ℕ) (u : R) :
    InPatch q ((slots o).error w n u x) := by
  rw [Slots.error_apply,sub_eq_add_neg,← neg_one_smul ℝ]
  exact .add (hx.action o w u) (.smul _ (.add ((hx.total o).coef o o u)
    (.smul _ (hx.coef o o (d u)))))

omit [Fintype ι] in
theorem jump (o i : ι) (a : R) : InPatch q ((slots o).gap i a x) := by
  rw [Slots.gap_apply,sub_eq_add_neg,← neg_one_smul ℝ]
  exact .add (hx.coef o i a) (.smul _ (hx.coef o o a))

end InPatch
#print axioms local_rho
#print axioms InPatch.error
end ADM.Quantum.JetWard.Regulated
