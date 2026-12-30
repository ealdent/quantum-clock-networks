import ModularTime.ChainJet

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def moments (A : Module.End ℂ V) (e : V) (b : V →ₗ[ℂ] ℂ) : Seq :=
  fun k => b ((A^k) e)

theorem expansion (A : Module.End ℂ V) (e : V) (b : V →ₗ[ℂ] ℂ) (u : ℂ)
    (z : ℕ → V) (zero : z 0=e)
    (next : ∀ n, z (n+1) = A (z n)+u • b (z n) • e) (n : ℕ) :
    z (n+1) = (A^(n+1)) e + u • ∑ k ∈ range (n+1), b (z k) • (A^(n-k)) e := by
  induction n with
  | zero => rw [next,zero]; simp [zero]
  | succ n ih =>
    have w : ∀ i ∈ range (n+1), b (z i) • (A^(n+1-i)) e =
        A (b (z i) • (A^(n-i)) e) := by
      intro i h
      rw [Finset.mem_range] at h
      rw [map_smul,show n+1-i=n-i+1 by omega,pow_succ',Module.End.mul_apply]
    rw [next,sum_range_succ,sum_congr rfl w,← map_sum,Nat.sub_self,pow_zero,
      Module.End.one_apply,smul_add,← add_assoc,ih,map_add,map_smul,
      pow_succ' A (n+1),Module.End.mul_apply]

/-- Resolve a rank-one return by summing over the first separation. Only
identities along the actual input trajectory are required. -/
theorem renewal (A : Module.End ℂ V) (e : V) (b : V →ₗ[ℂ] ℂ) (u : ℂ)
    (z : ℕ → V) (zero : z 0=e)
    (next : ∀ n, z (n+1) = A (z n)+u • b (z n) • e) :
    Returns u (moments A e b) (fun i => b (z i)) := by
  constructor
  · simp [moments,zero]
  intro n
  rw [expansion A e b u z zero next n,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,moments]

end ModularTime.Harmonics

