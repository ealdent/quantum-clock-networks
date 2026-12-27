import Formal.ClockInterveneStack

/-! A rationally shared local gap has an integer multiple realizable by a finite batch. Only rational coefficients are cleared, and the physical energy values may be arbitrary reals. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective
open scoped Classical
variable {A B C D : Type}
theorem clear_denominators {S : Set Vector} {w : Vector} (h : w ∈ Submodule.span ℚ S) :
    ∃ n : ℕ, 0 < n ∧ n • w ∈ AddSubgroup.closure S := by
  induction h using Submodule.span_induction with
  | mem x k => exact ⟨1,by norm_num,by rw [one_smul]; exact AddSubgroup.subset_closure k⟩
  | zero => exact ⟨1,by norm_num,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n,d,f⟩ := a
    obtain ⟨m,e,g⟩ := b
    refine ⟨m*n,Nat.mul_pos e d,?_⟩
    rw [smul_add,mul_smul,Nat.mul_comm m n,mul_smul]
    exact add_mem (nsmul_mem f _) (nsmul_mem g _)
  | smul a x _ k =>
    obtain ⟨n,d,f⟩ := k
    refine ⟨a.den*n,Nat.mul_pos (Nat.pos_of_ne_zero a.den_ne_zero) d,?_⟩
    rw [mul_smul,smul_comm n a,← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,
      Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
    exact (AddSubgroup.closure S).zsmul_mem f _

def space (H : A → ℝ) (K : B → ℝ) (ρ : Table (A × B)) :=
  Submodule.span ℚ (moves H K ρ)

theorem subset {H : A → ℝ} {K : B → ℝ} {ρ : Table (A × B)}
    {n : ℕ} {w : Vector} (h : w ∈ reaches H K ρ n) : w ∈ space H K ρ := by
  obtain ⟨f,a,rfl⟩ := (reachable _ _ _ _ _).mp h
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (a i)

theorem realize [Fintype A] [Fintype B] {H : A → ℝ} {K : B → ℝ}
    {ρ : Table (A × B)} (s : State ρ) {w : Vector} (h : w ∈ space H K ρ) :
    ∃ n : ℕ, 0 < n ∧ n • w ∈ allSizes H K s := by
  rw [group_generated]
  exact clear_denominators h

def shared (J : Laws A B C D) (ρ : Table (A × B)) (τ : Table (C × D)) :=
  ∃ w : Vector, w ∈ space J.h J.k ρ ∧ w ∈ space J.l J.m τ ∧ w.1+w.2 ≠ 0

def repeatLaw (J : Laws A B C D) (n : ℕ) :
    Laws (Copies A n) (Copies B n) (Copies C n) (Copies D n) :=
  ⟨many n J.h,many n J.k,many n J.l,many n J.m⟩

theorem meet (J : Laws A B C D) (ρ : Table (A × B)) (τ : Table (C × D)) (n : ℕ) :
    (repeatLaw J n).active (power n ρ) (power n τ) ↔
    ∃ w : Vector, w ∈ reaches J.h J.k ρ n ∧ -w ∈ reaches J.l J.m τ n ∧ w.1+w.2 ≠ 0 := by
  constructor
  · rintro ⟨x,y,⟨a,b⟩,k,r,t⟩
    refine ⟨_,⟨_,_,r,rfl⟩,⟨_,_,t,?_⟩,?_⟩
    · simp only [Laws.firstSite,Laws.secondSite,repeatLaw,sumLaw] at a b
      ext <;> simp only [move,order,Equiv.coe_fn_mk,Prod.fst_neg,Prod.snd_neg] <;> linarith
    · simp only [Laws.clocks,repeatLaw,sumLaw] at k
      simp only [move]
      intro g
      apply k
      linarith
  rintro ⟨_,⟨i,j,r,rfl⟩,⟨x,y,t,e⟩,k⟩
  refine ⟨order.symm (i,x),order.symm (j,y),?_,?_,r,t⟩
  · simp only [Laws.sameLocal,Laws.firstSite,Laws.secondSite,repeatLaw,sumLaw,order,Equiv.coe_fn_symm_mk]
    simp only [move,Prod.neg_mk,Prod.mk.injEq] at e
    constructor <;> linarith [e.1,e.2]
  simp only [Laws.clocks,repeatLaw,sumLaw,Equiv.apply_symm_apply]
  intro g
  apply k
  simp only [move]
  linarith
end Collective

end ClockNetwork.Intervene.Visibility
