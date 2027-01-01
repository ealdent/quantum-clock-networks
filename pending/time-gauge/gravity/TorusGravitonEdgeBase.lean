import TorusGravitonShift

/-! # Tapered moments on neutral pairs -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

def taper (L j : ℕ) : ℝ := ((L-j : ℕ):ℝ) / (L:ℝ)

def moment (L d : ℕ) (X : ℕ → ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range L, (taper L j : ℂ) * X j (j+d)

def shift (i : Site) (L : ℕ) : End :=
  ∑ j ∈ Finset.range L, (taper L j:ℂ) • restricted i j (j+1)

def diag (i : Site) (L : ℕ) : End :=
  ∑ j ∈ Finset.range L, (taper L j:ℂ) • restricted i j j

#print axioms taper
#print axioms moment
#print axioms shift
#print axioms diag

end ADM.Quantum.Osgood.Pair.Edge
