import OrderKineticScale
import OrderKineticZero

/-! # Local nilpotence of the scalar kinetic term on each finite scalar spectrum -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem scalarK_pow_degree {l : ℤ} {p : Wave} (h : Eigen rho 1 l p) (k : ℕ) :
    Eigen rho 1 (l - 2*k) ((scalarK ^ k) p) := by
  induction k with
  | zero => simpa only [pow_zero,Module.End.one_apply,Nat.cast_zero,mul_zero,sub_zero]
      using h
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,show l - 2*((k+1:ℕ):ℤ) = l - 2*k - 2 by omega]
    exact scalarK_degree ih

theorem scalarK_pow_zero {l : ℤ} {p : Wave} (h : Eigen rho 1 l p) {k : ℕ}
    (hk : l < 2*k) : (scalarK ^ k) p = 0 :=
  negative_zero (scalarK_pow_degree h k) (by omega)

theorem scalarK_nil {p : Wave} (hp : p ∈ scalarPoly) :
    ∃ m : ℕ, ∀ k ≥ m, (scalarK ^ k) p = 0 := by
  refine scalar_flow.split (P := fun _ => True) ⊤ (fun _ _ => trivial) (p:=p) trivial hp
    (R' := fun p => ∃ m : ℕ, ∀ k ≥ m, (scalarK ^ k) p = 0) ?_ ?_ ?_
  · exact ⟨0,fun k _ => map_zero _⟩
  · intro p q a b
    obtain ⟨m,hm⟩ := a
    obtain ⟨n,hn⟩ := b
    exact ⟨max m n,fun k hk => by
      rw [map_add,hm k ((le_max_left _ _).trans hk),hn k ((le_max_right _ _).trans hk),add_zero]⟩
  · intro l _ p _ h
    exact ⟨l.toNat + 1,fun _ hk => scalarK_pow_zero h (by omega)⟩

#print axioms scalarK_at
#print axioms scalarK_joint
#print axioms negative_zero
#print axioms scalarK_pow_zero
#print axioms scalarK_nil

end ADM.Quantum.Response.Order
