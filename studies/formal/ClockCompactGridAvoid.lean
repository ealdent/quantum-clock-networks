import Formal.ClockSumCapacityNear

/-!
Assign one integer at a time. Each affine collision with a nonzero current coefficient forbids at most one choice. Earlier constraints that do not see this coordinate survive unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}


theorem escape (a c : J → ℝ) :
    ∃ n : ℕ, n ≤ Fintype.card J ∧ ∀ j, a j ≠ 0 → c j + a j * n ≠ 0 := by
  let root := fun j => ⌊-c j / a j⌋₊
  have h : (univ.image root).card < (range (Fintype.card J+1)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le (card_image_le.trans_eq card_univ)
  obtain ⟨n,m,p⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨n,Nat.le_of_lt_succ (mem_range.mp m),fun j b e => p ?_⟩
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  have u : -c j / a j = (n:ℝ) := (div_eq_iff b).mpr (by nlinarith)
  simp [root,u]

omit [Fintype Z] in
theorem avoid (a : J → Z → ℝ) (c : J → ℝ) (S : Finset Z) :
    ∃ v : Z → ℕ, (∀ i, v i ≤ Fintype.card J) ∧
      ∀ j, (∃ i ∈ S, a j i ≠ 0) → c j + ∑ i ∈ S, a j i * v i ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => Nat.zero_le _,by simp⟩
  | @insert i S b ih =>
    obtain ⟨v,p,g⟩ := ih
    obtain ⟨n,q,r⟩ := escape (fun j => a j i) (fun j => c j + ∑ k ∈ S, a j k * v k)
    let u : Z → ℕ := fun k => if k = i then n else v k
    refine ⟨u,fun k => ?_,fun j t => ?_⟩
    · unfold u
      split
      · exact q
      exact p k
    have e : ∑ k ∈ S, a j k * u k = ∑ k ∈ S, a j k * v k := by
      exact sum_congr rfl fun k h => by simp [u,ne_of_mem_of_not_mem h b]
    rw [sum_insert b,e,show u i = n by simp [u],add_comm (a j i * _),← add_assoc]
    by_cases h : a j i = 0
    · rw [h,zero_mul,add_zero]
      obtain ⟨k,l,m⟩ := t
      exact g j ⟨k,(mem_insert.mp l).resolve_left (by rintro rfl;exact m h),m⟩
    exact r j h

end ClockNetwork.CompactGrid
