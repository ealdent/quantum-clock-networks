import SplitFlatPairBase

/-! # Separated two-particle tests with a transverse traceless polarization -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

def test (x : Cell n) : Repeat.End :=
  (Repeat.Fock n).φ (x,(1,1),false) - (Repeat.Fock n).φ (x,(2,2),false)

def packet (x : Cell n) : Repeat.State :=
  (test x * test (jump x)) 1

#print axioms test
#print axioms packet

end ADM.Split.FlatPair
