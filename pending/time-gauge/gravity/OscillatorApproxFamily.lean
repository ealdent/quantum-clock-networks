import OscillatorApproxCoefficients

/-! # Simultaneous approximation of a core-valued section and its first jet -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Intermediate expressions allow pointwise polynomial labels. Finite
projection makes them genuine test sections. The first-order rule is an
actual variation at every input, including near the band boundary. -/
structure Family (K : Band) (f : R → P) (g : R → R → P) where
  value : ℕ → R → P
  slope : ℕ → R → R → P
  finite : ∀ n {F}, Cyl F → Section (fun σ => value n (F σ))
  germ : ∀ n σ r, Tangent (fun t : ℝ => value n (σ + t • r)) (slope n σ r)
  tracks : ∀ M, Tracks (X := Sample K M) (fun n x => value n x.σ) (fun x => f x.σ)
  first : ∀ M, Tracks (X := Sample K M)
    (fun n x => slope n x.σ x.r) (fun x => g x.σ x.r)

namespace Family
variable {K : Band} {f h : R → P} {g k : R → R → P}

def constant (K : Band) (p : P) : Family K (fun _ => p) (fun _ _ => 0) where
  value _ _ := p
  slope _ _ _ := 0
  finite _ _ _ := .constant _
  germ _ _ _ := .constant _
  tracks _ := .constant _
  first _ := .constant _

def add (a : Family K f g) (b : Family K h k) :
    Family K (fun σ => f σ + h σ) (fun σ r => g σ r + k σ r) where
  value n σ := a.value n σ + b.value n σ
  slope n σ r := a.slope n σ r + b.slope n σ r
  finite n _ hc := (a.finite n hc).add (b.finite n hc)
  germ n σ r := (a.germ n σ r).add (b.germ n σ r)
  tracks M := (a.tracks M).add (b.tracks M)
  first M := (a.first M).add (b.first M)

def smul (z : ℂ) (a : Family K f g) :
    Family K (fun σ => z • f σ) (fun σ r => z • g σ r) where
  value n σ := z • a.value n σ
  slope n σ r := z • a.slope n σ r
  finite n _ hc := (a.finite n hc).smul z
  germ n σ r := (a.germ n σ r).scale z
  tracks M := (a.tracks M).smul z
  first M := (a.first M).smul z

def up {L : R → R} {l : R → R → R} (a : Family K f g) (b : Coefficient K L l) :
    Family K (fun σ => rise (L σ) (f σ))
      (fun σ r => rise (l σ r) (f σ) + rise (L σ) (g σ r)) where
  value n σ := rise (b.value n σ) (a.value n σ)
  slope n σ r := rise (b.slope n σ r) (a.value n σ) + rise (b.value n σ) (a.slope n σ r)
  finite n _ hc := (a.finite n hc).up (b.finite n hc)
  germ n σ r := by
    simpa only [zero_smul,add_zero] using (a.germ n σ r).up (b.germ n σ r)
  tracks M := (a.tracks M).up (b.tracks M)
  first M := .add (.up (b.first M) (a.tracks M)) (.up (b.tracks M) (a.first M))

theorem retarget (a : Family K f g) (hf : ∀ σ, h σ = f σ) (hg : ∀ σ r, k σ r = g σ r) :
    Nonempty (Family K h k) := by
  rw [funext hf,funext (fun σ => funext (hg σ))]
  exact ⟨a⟩

#print axioms up
#print axioms retarget
end Family
end ADM.Quantum.HalfFock.Oscillator.Approx
