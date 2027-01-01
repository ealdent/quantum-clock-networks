import ExpandingExponential
import MomentRead
import ShapeSector

/-! # Polynomial test waves for the Mellin insertion and the full phase

Each cutoff is an element of the original ADM test space. A finite word
acts before either cutoff is removed. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130

open Order Order.Family

/-- Finite superposition, with coefficients of the approximating polynomial. -/
def sumWave (F : ℕ →₀ ℂ) (p : ℕ → Wave) : Wave :=
  F.sum (fun j c => c • p j)

theorem sumWave_act (A : Op) (F : ℕ →₀ ℂ) (p : ℕ → Wave) :
    A (sumWave F p) = sumWave F (Family.act A p) := by
  simp only [sumWave,map_finsuppSum,map_smul,Family.act_at]

theorem sumWave_at (F : ℕ →₀ ℂ) (p : ℕ → Wave) (z : Q) :
    (sumWave F p).val z = F.sum (fun j c => c * (p j).val z) := by
  simp only [sumWave,Finsupp.sum,Submodule.coe_sum,Finset.sum_apply,w_smul]

theorem sumWave_limit (α : ℂ) {p : ℕ → Wave} (hp : p ∈ tower invariantRatio)
    {z : Q} (hz : ShapeTime.Regular z) :
    Tendsto (fun n => (sumWave (approximants α n) p).val z) atTop
      (𝓝 (readPower α z p)) := by
  simp only [sumWave_at]
  exact readPower_limit α hz hp

/-- First index for Mellin powers, second for the combined Taylor phase.
Neither index depends on the operator word being tested. -/
def polynomialWave (c a m : ℝ) (α : ℂ) (p : ℕ → Wave) (n k : ℕ) : Wave :=
  Taylor.cutoff (Taylor.phase c a m) (sumWave (approximants α n) p) k

theorem preserves_run {U : Submodule ℂ Family.E} {F : Op → Op} {xs : List Op}
    (h : ∀ A ∈ xs, Preserves U (F A)) : Preserves U (Taylor.run F xs) := by
  have e (ys : List Op) (hy : ∀ A ∈ ys, Preserves U (F A))
      (L : Op) (hl : Preserves U L) :
      Preserves U (ys.foldl (fun T A => T * F A) L) := by
    induction ys generalizing L with
    | nil => exact hl
    | cons A ys ih =>
      rw [List.foldl_cons]
      refine ih (fun B hb => hy B (List.mem_cons_of_mem _ hb)) _ ?_
      intro p hp
      exact hl (hy A List.mem_cons_self hp)
  exact e xs h 1 (fun _ hp => hp)

theorem frame_D (c a m : ℝ) (X : Vec R) : frame c a m (D X) = D X := by
  rw [frame,tilt_fix _ _ _ (D_volume_mult X),tilt_fix _ _ _ (static_curvature X),
    tilt_fix _ _ _ (static_square X)]

theorem spatial_twice (X : Vec R) : Twice (D X) := by
  intro b d e
  rw [D_mul,left_smul,br_mult,smul_zero,left_zero]

/-- Lapses, shifts, cosmological constants and interactions are independent
from letter to letter. No field equation is used in this closure check. -/
def ADMword (xs : List Op) : Prop :=
  ∀ A ∈ xs, (∃ u Λ N, A = H u Λ N) ∨ (∃ X, A = D X)

theorem ADMword.twice {xs : List Op} (h : ADMword xs) : ∀ A ∈ xs, Twice A := by
  intro A hA
  rcases h A hA with ⟨u,Λ,N,rfl⟩|⟨X,rfl⟩
  · exact proper_twice u Λ N
  · exact spatial_twice X

theorem ADMword.preserves {xs : List Op} (h : ADMword xs) (c a m : ℝ) (Y : L) :
    ∀ A ∈ xs, Preserves (tower Y) (frame c a m A) := by
  intro A hA
  rcases h A hA with ⟨u,Λ,N,rfl⟩|⟨X,rfl⟩
  · have t : Preserves (tower Y) (H u Λ N) := fun _ e => tower_H _ _ _ e
    have b (x : L) : Preserves (tower Y) (mult x) := fun _ e => tower_mult _ e
    exact (((t.tilt (b metric.v) _).tilt (b Conformal.curvature) _).tilt (b square) _)
  · rw [frame_D]
    exact tower_family_D Y X

#print axioms sumWave_limit
#print axioms preserves_run
#print axioms frame_D
#print axioms ADMword.twice
#print axioms ADMword.preserves
end ADM.Quantum.Response.Mellin
