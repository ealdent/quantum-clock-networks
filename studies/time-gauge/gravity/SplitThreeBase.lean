import SplitRepeatVacuum

/-! # Divided metric trace derivatives for the three-normal bracket -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- The normalized coefficient of a simultaneous metric trace translation. -/
def jetBlock (r : ℕ) (P : Chart n Slot) : Chart n Slot :=
  ((traced (diagStep n))^[r] P).scale (r.factorial : ℝ)⁻¹

def localJet (r : ℕ) (e : E) (x : Cell n) : End :=
  (jetBlock r (expand n e x)).wick (Fock n)

def jet (n r : ℕ) (e : E) : End :=
  (jetBlock r (grid n e)).wick (Fock n)

def smear (n : ℕ) (f : R) (O : Cell n → End) : End :=
  (count n : ℂ)⁻¹ • ∑ x, (TorusSpace.eval (node n x) f : ℂ) • O x

def K7 (x : Cell n) : End := localJet 7 kinetic x
def K8 (x : Cell n) : End := (flatBlock x).wick (Fock n)
def U7 (x : Cell n) : End := localJet 7 potential x
def H6 (x : Cell n) : End := localJet 6 (.add kinetic potential) x

/-- Sum of the two diagonal metric components transverse to coordinate zero. -/
def trans (x : Cell n) : End :=
  (Fock n).φ (x,(1,1),false) + (Fock n).φ (x,(2,2),false)

#print axioms jetBlock
#print axioms localJet
#print axioms jet
#print axioms smear
#print axioms K7
#print axioms K8
#print axioms U7
#print axioms H6
#print axioms trans

end ADM.Split.Three
