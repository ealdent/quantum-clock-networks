import DiffJetChain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign

/-! # Full symmetry of finite real Fréchet jets via adjacent transpositions -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

open Equiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

private theorem first_two {n : ℕ} (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x v =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (v 0) (v (Fin.succ 0))
        (Fin.tail (Fin.tail v)) := by
  rw [iteratedFDeriv_succ_apply_left,iteratedFDeriv_succ_eq_comp_left]
  have H := LinearIsometryEquiv.comp_fderiv (𝕜:=ℝ)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x:=x)
  exact congrArg (fun p : E →L[ℝ] E [×n+1]→L[ℝ] F => p (v 0) (Fin.tail v)) H

private theorem first_swap {n : ℕ} (hf : ContDiffAt ℝ (n+2 : ℕ) f x)
    (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x (v ∘ swap 0 (Fin.succ 0)) =
      iteratedFDeriv ℝ (n+2) f x v := by
  have hs : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by simp [add_comm])
  have hsymm := hs.isSymmSndFDerivAt (by simp)
  have ht : Fin.tail (Fin.tail (v ∘ swap 0 (Fin.succ 0))) = Fin.tail (Fin.tail v) := by
    funext i
    change v (swap _ _ i.succ.succ) = v i.succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i (Fin.succ_inj.mp h))]
  rw [first_two,first_two,Function.comp_apply,Function.comp_apply,swap_apply_left,
    swap_apply_right,ht,hsymm.eq]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem next_tail {n : ℕ} (v : Fin (n+2) → E) (i : Fin n) :
    Fin.tail (v ∘ swap i.succ.castSucc i.succ.succ) =
    Fin.tail v ∘ swap i.castSucc i.succ := by
  funext j
  change v (swap i.succ.castSucc i.succ.succ j.succ) = v (swap i.castSucc i.succ j).succ
  rw [Fin.castSucc_succ,swap_apply_def,swap_apply_def]
  simp only [Fin.succ_inj]
  split_ifs <;> rfl

private theorem adjacent {n : ℕ} (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (i : Fin n) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact first_swap hf v
    | succ i =>
      have hg : (fun y => iteratedFDeriv ℝ (n+1) f y
          (Fin.tail v ∘ swap i.castSucc i.succ)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v) := by
        filter_upwards [hf.eventually (by simp)] with y hy
        exact ih (hy.of_le (by exact_mod_cast Nat.le_succ (n+1))) i _
      have hd := hf.differentiableAt_iteratedFDeriv
        (m:=n+1) (by exact_mod_cast Nat.lt_succ_self (n+1))
      have he : (v ∘ swap i.succ.castSucc i.succ.succ) 0 = v 0 := by
        rw [Function.comp_apply,Fin.castSucc_succ,swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      rw [iteratedFDeriv_succ_apply_left,iteratedFDeriv_succ_apply_left,he,next_tail,
        ← fderiv_continuousMultilinear_apply_const_apply hd,
        ← fderiv_continuousMultilinear_apply_const_apply hd,hg.fderiv_eq]

theorem symmetric {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (σ : Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero => rw [show v ∘ σ = v from Subsingleton.elim _ _]
  | succ n =>
    have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    revert v
    refine Submonoid.closure_induction ?_ ?_ ?_ hm
    · rintro _ ⟨i,rfl⟩ v
      exact adjacent hf i v
    · intro v
      rfl
    · intro a b _ _ ha hb v
      exact (hb (v ∘ a)).trans (ha v)

#print axioms symmetric
end ADM.DiffJet
