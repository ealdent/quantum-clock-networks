import Formal.ClockSignWindowOrbit

/-!
Any vector invisible to the last d readings is invisible to the next one. Shift one linear dependence so its final nonzero coefficient lands exactly at that next reading.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}

theorem dependence (f : ℕ → X → ℂ) (b : Fintype.card X ≤ d) :
    ∃ z : Fin (d+1) → ℂ, (∑ i, z i • f i.val) = 0 ∧
      ∃ i, z i ≠ 0 ∧ ∀ j, z j ≠ 0 → j.val ≤ i.val := by
  have p : ¬ LinearIndependent ℂ (sectionOf f (d+1)) := by
    intro e
    have q := e.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at q
    omega
  obtain ⟨z,a,k,h⟩ := Fintype.not_linearIndependent_iff.mp p
  obtain ⟨i,v,m⟩ := exists_max_image (univ.filter (fun j => z j ≠ 0)) Fin.val
    ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨z,a,i,(mem_filter.mp v).2,fun j q => m _ (mem_filter.mpr ⟨mem_univ _,q⟩)⟩

theorem combine {m : ℕ} {z : Fin m → ℂ} {v : Fin m → X → ℂ}
    (e : (∑ i, z i • v i) = 0) (x : X → ℂ) :
    ∑ i, z i * dot x (v i) = 0 := by
  have g := congrArg (dot x) e
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Pi.zero_apply,
    mul_zero,sum_const_zero] at g
  rw [sum_comm] at g
  refine Eq.trans ?_ g
  exact sum_congr rfl fun i _ => by
    rw [dot,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem past (u : Orbit f) (b : Fintype.card X ≤ d) (p : d ≤ n)
    (e : ∀ i, i < n → n ≤ i+d → dot x (f i) = 0) : dot x (f n) = 0 := by
  obtain ⟨z,a,i,h,w⟩ := dependence f b
  obtain ⟨U,_,q⟩ := move u (d+1) (n-i.val)
  have g := congrArg (fun y => U *ᵥ y) a
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,q,Matrix.mulVec_zero] at g
  have k := combine g x
  rw [sum_eq_single i] at k
  · rw [Nat.sub_add_cancel (by omega)] at k
    exact (mul_eq_zero.mp k).resolve_left h
  · intro j _ r
    by_cases t : z j = 0
    · rw [t,zero_mul]
    have v := w _ t
    have ne : j.val ≠ i.val := fun o => r (Fin.ext o)
    rw [e _ (by omega) (by omega),mul_zero]
  · simp

end ClockNetwork.SignWindow
