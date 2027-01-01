import SplitFlatGramBase
import SplitFlatPairBase
import SplitSemiWick

/-! # The momentum generating a transverse traceless metric perturbation -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

def minusP (x : Cell n) : Repeat.End :=
  (Repeat.Fock n).φ (x,(2,2),true) - (Repeat.Fock n).φ (x,(1,1),true)

#print axioms minusP
end ADM.Split.FlatPair
