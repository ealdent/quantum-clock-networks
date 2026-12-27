import Formal.ClockWitnessPerturb

/-!
Matching upper and lower bounds for how well an interacting
memory can record a common tick in an exact eigenstate.
The interaction in the existence theorem can act on both banks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ a : ℝ}
variable (f : Ladder F A B E δ) (h : 0 ≤ a) (hd : 1 < d)
variable (H : Operator Y) (Q : Meter d Y)

include f hd h
theorem ceiling (p : δ ≠ 0) (u : (X × X) × Y → ℂ)
    (n : weight u = 1) (z : success A B u = 1)
    (V : Operator ((X × X) × Y)) (b : BoundedBy V (budget d δ a))
    (r : ℝ) (e : Eigen (joined F H+V) r u) :
    guess A Q u ≤ score (pointer d).detector (record d a) := by
  apply limited f h hd H Q p u n z r
  rw [size_on_state _ V _ _ e]
  simpa only [n,mul_one] using b u

theorem attainable (s : SymmetricOp F) :
    ∃ (u : (X × X) × ZMod d → ℂ) (V : Operator ((X × X) × ZMod d)),
      weight u = 1 ∧ success A B u = 1 ∧
      guess A (pointer d).detector u = score (pointer d).detector (record d a) ∧
      SymmetricOp V ∧ BoundedBy V (budget d δ a) ∧ weight (V u) = budget d δ a ∧
      Eigen (joined F 0 + V) E u := by
  obtain ⟨n,z,g,k⟩ := realizes f h hd
  obtain ⟨W,r,b,x,y⟩ := correction _ _ _ (joined_sym _ _ s zero_sym) n (least E F f _)
  rw [k] at y b
  exact ⟨_,W,n,z,g,r,b,y,x⟩

omit f h hd in
theorem full_budget : budget d δ 0 = δ^2 * spread d := by
  have g : mass (record d 0) = 1 := unit_record _ le_rfl
  rw [budget,full_penalty (pointer d).detector _ (full_record.trans g.symm),g,mul_one]

omit h in
theorem perfectly_readable (s : SymmetricOp F) :
    ∃ (u : (X × X) × ZMod d → ℂ) (V : Operator ((X × X) × ZMod d)),
      weight u = 1 ∧ success A B u = 1 ∧ guess A (pointer d).detector u = 1 ∧
      SymmetricOp V ∧ BoundedBy V (δ^2 * spread d) ∧
      weight (V u) = δ^2 * spread d ∧ Eigen (joined F 0 + V) E u := by
  have k := attainable f (a:=0) le_rfl hd s
  simpa only [full_budget,full_record] using k

end ClockNetwork.Witness
