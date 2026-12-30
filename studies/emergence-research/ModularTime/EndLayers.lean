import ModularTime.EndHalf

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I : Type*} {P Q : I → Op H} {x : H} {n : ℕ}

/-- Low k is the space below level k. The leading vector at step k is
axis k i at the most recent label i, with a real path weight. Only the
top transition may differ for the two devices. -/
structure Layers (P Q : I → Op H) (x : H) (n : ℕ) where
  low : ℕ → Submodule ℂ H
  nested : Monotone low
  axis : ℕ → I → H
  start : ∀ i, axis 0 i=x
  inside : ∀ k, k ≤ n → ∀ i, axis k i ∈ low (k+1)
  advance : ∀ k, k ≤ n → ∀ i v, v ∈ low k →
    P i v=Q i v ∧ P i v ∈ low (k+1)
  step : ∀ k, k < n → ∀ i j, ∃ a : ℝ,
    P i (axis k j) - (a:ℂ) • axis (k+1) i ∈ low (k+1)
  last : H
  apart : ∀ u ∈ low (n+1), ⟪u,last⟫_ℂ=0
  edge : ∀ i j, ∃ z : ℂ, ∃ u ∈ low (n+1),
    P i (axis n j)=u+z • last ∧ Q i (axis n j)=u+conj z • last

namespace Layers
variable (L : Layers P Q x n)
include L

theorem lead (l : List I) (h : l.length ≤ n) (i : I) :
    op P l x=op Q l x ∧ op P l x ∈ L.low (l.length+1) ∧
      ∃ j, ∃ a : ℝ, ∃ u ∈ L.low l.length, op P l x=u+(a:ℂ) • L.axis l.length j := by
  induction l with
  | nil =>
    refine ⟨rfl,?_,i,1,0,Submodule.zero_mem _,?_⟩
    · simpa only [L.start,op,List.length_nil] using L.inside 0 (Nat.zero_le _) i
    · simp [op,L.start]
  | cons b l ih =>
    rw [List.length_cons] at h
    obtain ⟨eq,mem,j,a,u,hu,p⟩ := ih (by omega)
    obtain ⟨q,r⟩ := L.advance _ h b _ mem
    refine ⟨by rw [op,op,← eq,q],r,?_⟩
    obtain ⟨c,v⟩ := L.step l.length h b j
    obtain ⟨_,w⟩ := L.advance l.length (by omega) b u hu
    let y := P b (L.axis l.length j) - (c:ℂ) • L.axis (l.length+1) b
    refine ⟨b,a*c,P b u + (a:ℂ) • y,Submodule.add_mem _ w (Submodule.smul_mem _ _ v),?_⟩
    simp only [op,p,List.length_cons,y,map_add,map_smul,Complex.ofReal_mul]
    module

end Layers

end ModularTime.Endpoints

