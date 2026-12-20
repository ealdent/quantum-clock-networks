import Formal.ClockLampOrbitDescent

/-!
Iterate the elimination on the strictly positive support.
The surviving columns are linearly independent and achieve
at least the original reward.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {A : Type} [Fintype A] {X : Type} [AddCommGroup X] [Module ℝ X]

theorem discard {Y : Type} [AddCommMonoid Y] {y : A → ℝ} (m : ∀ i, 0 ≤ y i)
    (f : A → Y) (h : ∀ i, y i = 0 → f i = 0) :
    (∑ i : {j // 0 < y j}, f i.val) = ∑ j, f j := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun i => rfl)
  intro i l
  apply h i
  exact le_antisymm (le_of_not_gt fun e => l ⟨⟨i,e⟩,rfl⟩) (m i)

theorem sparse (n : ℕ) (x : A → X × ℝ) (m : ∀ i, (x i).2 = 1)
    (b w : A → ℝ) (p : ∀ i, 0 < w i) (l : Fintype.card A ≤ n) :
    ∃ (B : Type) (_ : Fintype B) (f : B → A) (u : B → ℝ),
      LinearIndependent ℝ (x ∘ f) ∧ (∀ i, 0 < u i) ∧
      ∑ i, u i • x (f i) = ∑ i, w i • x i ∧ ∑ i, w i*b i ≤ ∑ i, u i*b (f i) := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases h : LinearIndependent ℝ x
    · exact ⟨A,_,id,w,h,p,rfl,le_rfl⟩
    obtain ⟨y,r,⟨i,q⟩,e,j⟩ := descend x m h b w p
    let S := {k // 0 < y k}
    have g : Fintype.card S < n :=
      lt_of_lt_of_le (Fintype.card_subtype_lt (p:=fun k => 0 < y k) (x:=i) (by simp [q])) l
    obtain ⟨B,f,t,u,v,k,o,a⟩ := ih _ g (fun z : S => x z.val) (fun z => m _)
      (fun z => b z.val) (fun z => y z.val) (fun z => z.property) le_rfl
    refine ⟨B,f,fun z => (t z).val,u,v,k,o.trans ?_,j.trans (le_trans ?_ a)⟩
    · exact (discard r (fun i => y i • x i) (by intro i z; simp [z])).trans e
    exact (discard r (fun i => y i*b i) (by intro i z; simp [z])).ge

end ClockNetwork.LampOrbit
