import JetWardConormal
import JetWardCasimir

/-! # The order-n quotient has total weight plus n -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 1210000

variable {ι : Type} {V : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

namespace Slots
variable (A : Slots ι V) (w : ι → ℝ)

def error (n : ℕ) (h : R) : Module.End ℝ V :=
  A.action w h - (A.m A.o h * A.total + ((∑ i, w i) + (n:ℝ)) • A.m A.o (d h))

theorem error_apply (n : ℕ) (h : R) (x : V) :
    A.error w n h x = A.action w h x - (A.m A.o h (A.total x) +
      ((∑ i, w i) + (n:ℝ)) • A.m A.o (d h) x) := rfl

theorem error_base (h : R) (x : V) :
    A.error w 0 h x = ∑ i, (A.gap i h (A.p i x) + w i • A.gap i (d h) x) := by
  rw [error_apply,A.action_apply,A.total_apply,Nat.cast_zero,add_zero,map_sum,Finset.sum_smul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gap_apply,gap_apply,smul_sub]
  abel

theorem error_jump (n : ℕ) (h : R) (i : ι) (t : R) (x : V) :
    A.error w (n+1) h (A.gap i t x) = A.gap i t (A.error w n h x) +
      (A.gap i (h*d t) x - A.m A.o h (A.gap i (d t) x) - A.m A.o (d h) (A.gap i t x)) := by
  have e : A.action w h (A.gap i t x) = A.gap i t (A.action w h x) + A.gap i (h*d t) x := by
    simp only [gap_apply,map_sub,A.action_m]
    abel
  rw [error_apply,error_apply,e,A.total_gap,map_add,Nat.cast_succ]
  simp only [map_sub,map_add,map_smul,A.slide]
  module

theorem error_mem {n : ℕ} {h : R} {x : V} (hh : Trig h) (hx : x ∈ A.layer n) :
    A.error w n h x ∈ A.layer (n+1) := by
  change A.Level n x at hx
  induction hx with
  | base x =>
    rw [A.error_base]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.add_mem _ (A.raises i hh (Level.base _))
      (Submodule.smul_mem _ _ (A.raises i hh.diff (Level.base _)))
  | zero n => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  | jump j g hx ih =>
    rw [A.error_jump]
    exact Submodule.add_mem _ (A.raises j g.trig ih) (A.conormal j hh g hx)

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def kernel (J : V →ₗ[ℝ] E) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪J x,J y⟫_ℝ)
    (by intros; simp only [map_add,inner_add_left])
    (by intros; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
    (by intros; simp only [map_add,inner_add_right])
    (by intros; simp only [map_smul,real_inner_smul_right,smul_eq_mul])

def Invariant (J : V →ₗ[ℝ] E) := ∀ h, Trig h → ∀ x y,
    ⟪J (A.action w h x),J y⟫_ℝ + ⟪J x,J (A.action w h y)⟫_ℝ = 0

theorem induced {n : ℕ} {J : V →ₗ[ℝ] E} (hk : A.layer (n+1) ≤ LinearMap.ker J)
    (he : A.Invariant w J) :
    A.line.Ward (A.layer n) ((∑ i, w i) + n) (kernel J) := by
  have e (h) (hh : Trig h) (x) (hx : x ∈ A.layer n) :
      J (A.action w h x) = J (A.line.rho ((∑ i, w i) + n) h x) := by
    have eq := LinearMap.mem_ker.mp (hk (A.error_mem w hh hx))
    rw [error_apply,map_sub,sub_eq_zero] at eq
    exact eq
  refine ⟨fun u x hx => A.coefficient A.o u hx,fun _ hx => A.total_mem hx,?_⟩
  intro h hh x y hx hy
  have d := he h hh x y
  rw [e h hh x hx,e h hh y hy] at d
  exact d

theorem shorten (hw : 1 < ∑ i, w i) {n : ℕ} {J : V →ₗ[ℝ] E}
    (hk : A.layer (n+1) ≤ LinearMap.ker J) (he : A.Invariant w J) :
    A.layer n ≤ LinearMap.ker J := by
  intro x hx
  have h : 1 < (∑ i, w i) + n := by
    have hn : 0 ≤ (n:ℝ) := by positivity
    linarith
  have e := (A.induced w hk he).vanish h hx hx
  exact LinearMap.mem_ker.mpr (inner_self_eq_zero.mp (show ⟪J x,J x⟫_ℝ = 0 from e))

theorem vanish (hw : 1 < ∑ i, w i) {n : ℕ} {J : V →ₗ[ℝ] E}
    (hk : A.layer n ≤ LinearMap.ker J) (he : A.Invariant w J) : J = 0 := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (hk (Level.base x))
  | succ n ih => exact ih (A.shorten w hw hk he)

#print axioms error_mem
#print axioms induced
#print axioms shorten
#print axioms vanish
end Slots
end ADM.Quantum.JetWard
