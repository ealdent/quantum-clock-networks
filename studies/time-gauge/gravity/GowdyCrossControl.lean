import GowdyCrossPicardBase

/-! # Uniform error estimate required for propagation of spatial derivatives -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real

def Stability : Prop :=
  ∀ l r K : ℝ, 0 < l → l ≤ r → 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧ ∀ {s B D : ℝ} {u h : Bundle},
      s ∈ Icc l r → 0 ≤ B → 0 ≤ D → OnStrip u l r → Along u h l r →
      (∀ i x, |u i (s,x)| ≤ B) →
      (∀ i t x A, t ∈ Icc l r → (∀ j, |u j (t,x)| ≤ A) → |h i (t,x)| ≤ K*A + D) →
      BoundedBy u l r (C * (B + D))

#print axioms Stability

end ADM.Gowdy.Cross.Char
