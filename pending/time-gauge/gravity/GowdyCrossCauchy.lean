import GowdyCrossChar

/-! # Cauchy data and continuation criteria on closed positive strips -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real

abbrev Profile := Face → ℝ → ℝ

def Global (u : Bundle) := ∀ l r : ℝ, 0 < l → l ≤ r → Solves u l r

def Initial (f : Profile) :=
  (∀ i, Continuous (f i)) ∧ (∀ i, Function.Periodic (f i) (2*π))

def Starts (u : Bundle) (s : ℝ) (f : Profile) := ∀ i x, u i (s,x) = f i x

def LocalExistence : Prop :=
  ∀ a B : ℝ, 0 < a → 0 ≤ B → ∃ δ : ℝ, 0 < δ ∧
    ∀ l r s : ℝ, a ≤ l → s ∈ Icc l r → r-l ≤ δ →
    ∀ f : Profile, Initial f → (∀ i x, |f i x| ≤ B) →
    ∃ u : Bundle, Solves u l r ∧ Starts u s f

def Uniqueness : Prop :=
  ∀ {u v : Bundle} {l r s : ℝ}, Solves u l r → Solves v l r →
    0 < l → s ∈ Icc l r → (∀ i x, u i (s,x) = v i (s,x)) →
    ∀ i t x, t ∈ Icc l r → u i (t,x) = v i (t,x)

def Estimate : Prop :=
  ∀ {u : Bundle} {l r s B : ℝ}, Solves u l r → 0 < l → s ∈ Icc l r →
    0 ≤ B → (∀ i x, |u i (s,x)| ≤ B) →
    ∀ i t x, t ∈ Icc l r → |u i (t,x)| ≤ 2 * (s/l) * B

#print axioms Global
#print axioms LocalExistence
#print axioms Uniqueness
#print axioms Estimate

end ADM.Gowdy.Cross.Char
