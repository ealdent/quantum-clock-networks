import EinsteinVertexKernel

/-! The density is a finite algebraic expression. In particular it
commutes with pointwise evaluation and with rational-to-real casts. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

section
variable {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)

def map₂ (A : Tensor S) : Tensor T := fun i j => f (A i j)
def map₃ (H : Connection S) : Connection T := fun i j k => f (H i j k)

theorem map_contract (A : Tensor S) (G H : Connection S) :
    f (contract A G H) = contract (map₂ f A) (map₃ f G) (map₃ f H) := by
  simp only [contract_eq,map₂,map₃,map_sum,map_mul,map_sub]

theorem map_first (d : S) (G : Connection S) :
    map₃ f (first d G) = first (f d) (map₃ f G) := by
  funext a i j
  simp only [map₃,first,map_mul,map_add,map_sub]

theorem map_cross (d : S) (A : Tensor S) (G : Connection S) :
    map₃ f (cross d A G) = cross (f d) (map₂ f A) (map₃ f G) := by
  funext a i j
  simp only [map₃,cross,first,squareJet,raised,act,map₂,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul,map_add,map_sub]

theorem map_kernel (d : S) (A : Tensor S) (G H : Connection S) :
    f (kernel d A G H) = kernel (f d) (map₂ f A) (map₃ f G) (map₃ f H) := by
  have eq : map₂ f delta = delta := by
    funext i j
    by_cases h : i = j <;> simp [map₂,delta,h]
  have en : map₂ f (-A) = -map₂ f A := by
    funext i j
    simp only [map₂,Pi.neg_apply,map_neg]
  simp only [kernel,map_add,map_contract,map_first,map_cross,eq,en]
end

#print axioms map_kernel
end ADM.Quantum.EinsteinVertex
