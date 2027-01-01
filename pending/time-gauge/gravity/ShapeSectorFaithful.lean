import ShapeSector
import ShapePowerWitness
import Mathlib.Algebra.Polynomial.Roots

/-! # Faithfulness of all prescribed matter smearings in the specialized sector

On the unit-ratio locus every tower reduces pointwise to a genuine polynomial
in the power index. Multiplication by the shifted index cannot produce a
nonzero constant there. Arbitrary initial matter profiles on that locus
then separate the smearings, even when the frequency is zero. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem unit_ratio_polynomial {z : Q} (hz : region.read z invariantRatio = 1)
    {p : E} (hp : p ∈ tower invariantRatio) :
    ∃ f : Polynomial ℂ, ∀ j : ℕ, (p j).val z = f.eval (j:ℂ) := by
  refine tower_induction hp
    (P := fun q => ∃ f : Polynomial ℂ, ∀ j : ℕ, (q j).val z = f.eval (j:ℂ)) ?_ ?_ ?_ ?_
  · intro k f a w _
    have e (n : ℕ) : v₀ z (a * invariantRatio ^ n) = v₀ z a := by
      change avg (region.read z _) = avg (region.read z _)
      rw [map_mul (region.read z),map_pow,hz,one_pow,mul_one]
    refine ⟨f * Polynomial.C ((mult a w).val z),fun j => ?_⟩
    rw [w_smul,mult_apply,e,Polynomial.eval_mul,Polynomial.eval_C,mult_apply]
  · refine ⟨0,fun j => ?_⟩
    rw [Polynomial.eval_zero]
    rfl
  · rintro p q ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun j => by rw [Pi.add_apply,w_add,hf,hg,Polynomial.eval_add]⟩
  · rintro c p ⟨f,hf⟩
    exact ⟨Polynomial.C c * f,fun j => by
      rw [Pi.smul_apply,w_smul,hf,Polynomial.eval_mul,Polynomial.eval_C]⟩

theorem excited_null_constant (B : Theory) {z : Q} (hz : region.read z invariantRatio = 1)
    {p : E} (hp : p ∈ (excited B).null) {c : ℂ} (he : ∀ j : ℕ, (p j).val z = c) :
    c = 0 := by
  obtain ⟨q,hq,rfl⟩ := hp
  obtain ⟨f,hf⟩ := unit_ratio_polynomial hz hq
  have ep : Polynomial.C c = (Polynomial.X - Polynomial.C (excited B).α) * f := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨j,rfl⟩
    change (Polynomial.C c).eval (j:ℂ) =
      ((Polynomial.X - Polynomial.C (excited B).α) * f).eval (j:ℂ)
    rw [Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,← hf,← he j,shift_at,w_smul]
  have e := congrArg (Polynomial.eval (excited B).α) ep
  rw [Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,sub_self,zero_mul] at e
  exact e

theorem excited_difference (B : Theory) (N M : R) :
    insertion N - insertion M ∈ (excited B).null ↔ N = M := by
  constructor
  · intro h
    obtain ⟨z,_,_,hz,e⟩ := insertion_profiles (N-M) 1 (fun x => by rw [map_one]; exact zero_lt_one)
    apply sub_eq_zero.mp
    apply avg_square
    apply Complex.ofReal_eq_zero.mp
    apply excited_null_constant B hz h
    intro j
    rw [Pi.sub_apply,Submodule.coe_sub,Pi.sub_apply,e,e,one_pow,mul_one,sub_mul,
      map_sub,Complex.ofReal_sub]
  · rintro rfl
    rw [sub_self]
    exact (excited B).null.zero_mem

theorem excited_injective (B : Theory) :
    Function.Injective (fun N : R => (excited B).null.mkQ (insertion N)) := by
  intro N M h
  exact (excited_difference B N M).mp ((Submodule.Quotient.eq _).mp h)

theorem excited_nonzero (B : Theory) {N : R} (h : N ≠ 0) :
    insertion N ∉ (excited B).null := by
  intro e
  have k : insertion 0 = 0 := by
    funext j
    rw [insertion,map_zero,zero_mul,atom_zero]
    rfl
  apply h
  apply (excited_difference B N 0).mp
  rwa [k,sub_zero]

/-- Higher relative orders cannot identify distinct leading smearings. -/
theorem excited_rigidity (B : Theory) {N M : R} {p q : E}
    (hp : Small (excited B) 1 (p - insertion N))
    (hq : Small (excited B) 1 (q - insertion M))
    (h : Small (excited B) 1 (p - q)) : N = M := by
  have e : Small (excited B) 1 (insertion N - insertion M) := by
    rw [show insertion N - insertion M = (p - q) - ((p - insertion N) - (q - insertion M))
      by abel]
    exact h.sub (hp.sub hq)
  exact (excited_difference B N M).mp (((excited_pure B N).block.sub
    (excited_pure B M).block).separated e (by norm_num))

theorem excited_not_small (B : Theory) {N : R} (h : N ≠ 0) {p : E}
    (hp : Small (excited B) 1 (p - insertion N)) : ¬ Small (excited B) 1 p := by
  intro e
  have k := e.sub hp
  rw [sub_sub_cancel] at k
  exact excited_nonzero B h ((excited_pure B N).block.separated k (by norm_num))

#print axioms excited_rigidity
#print axioms excited_not_small
#print axioms unit_ratio_polynomial
#print axioms excited_null_constant
#print axioms excited_injective
#print axioms excited_nonzero

end ADM.Quantum.Response.Order.Family
