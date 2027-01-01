import TorusSharpFree

/-! # The weak adjoint graph and the closure of the physical core graph -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Every pair in the weak adjoint graph is approximable in both Hilbert norms
by a single sequence of core graph pairs. The product has its usual max norm. -/
def Maximal (A : Op D) : Prop :=
  ∀ x y : ↥neutral, (∀ z : D, ⟪j (A z),x⟫_ℂ = ⟪j z,y⟫_ℂ) →
    (x,y) ∈ closure (Set.range (fun z : D => (j z,j (A z))))

/-- Symmetry on the core gives the reverse inclusion by continuity. -/
theorem weak_of_mem_closure {A : Op D} (hs : NormalField.Sym j A) {x y : ↥neutral}
    (h : (x,y) ∈ closure (Set.range (fun z : D => (j z,j (A z))))) (z : D) :
    ⟪j (A z),x⟫_ℂ = ⟪j z,y⟫_ℂ := by
  have hc : IsClosed {p : ↥neutral × ↥neutral | ⟪j (A z),p.1⟫_ℂ = ⟪j z,p.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  exact closure_minimal (by rintro _ ⟨w,rfl⟩; exact hs z w) hc h

#print axioms Maximal
#print axioms weak_of_mem_closure

end ADM.Quantum.Sharp.Free
