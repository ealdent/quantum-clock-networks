import Curve

/- Curvature that leaves nothing symmetric stops everything. The rest of the
   universe is any quantum system, of any size. Its interactions with the
   clocks are the same at each reading. -/
namespace Frozen
open Finset Table Bend Curve

variable {K B ι V : Type*} [Field K] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
  {η : ι → K} {p : ι → Derivation K B B} {l : ι → ι → Derivation K B B} {r : ι → ι → ι → ι → B}

/-- A state of the clocks and another system. For each vector v of the other
    system, ψ v is the amplitude for v as a function of the reading. The
    constraints say that a shift of the clocks can be replaced by an operator
    of the other system, P for the interacting constraints and L for the idle
    ones. The commutators of the operators are those of the symmetric pattern
    with curvature Λ. -/
structure Timeless (Λ : K) (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) (P : ι → V →ₗ[K] V)
    (L : ι → ι → V →ₗ[K] V) (ψ : V →ₗ[K] B) : Prop where
  steps : ∀ i v, p i (ψ v) = ψ (P i v)
  spins : ∀ i j v, l i j (ψ v) = ψ (L i j v)
  table : ∀ i j v, P i (P j v) - P j (P i v) = Λ • L i j v

variable {Λ : K} {P : ι → V →ₗ[K] V} {L : ι → ι → V →ₗ[K] V} {ψ : V →ₗ[K] B}

/-- **What is left over does nothing to the other system**, whatever system it
    is. -/
theorem left (C : Curved η p l r) (T : Timeless Λ p l P L ψ) (i j : ι) (v : V) :
    algebraMap K B 2⁻¹ * ∑ k, ∑ m, sg B η k * sg B η m * r i j k m * ψ (L k m v) = algebraMap K B Λ * ψ (L i j v) := by
  have h : com (p i) (p j) (ψ v) = algebraMap K B Λ * ψ (L i j v) := by
    rw [com_apply, T.steps, T.steps, T.steps, T.steps, ← map_sub, T.table, map_smul, Algebra.smul_def]
  rw [← h, C.bend, mix_apply]
  simp only [T.spins]

/-- The curvature has nothing in common with the symmetric pattern: seen as a
    map from planes to planes, it does not multiply any plane or sum of planes
    by Λ. -/
def Generic (Λ : K) (η : ι → K) (r : ι → ι → ι → ι → B) : Prop := ∀ x : ι → ι → B, (∀ k m, x k m = - x m k) →
  (∀ i j, algebraMap K B 2⁻¹ * ∑ k, ∑ m, sg B η k * sg B η m * r i j k m * x k m = algebraMap K B Λ * x i j) →
  ∀ k m, x k m = 0

/-- **Without any symmetry left there is no time.** If the curvature is
    generic, no constraint changes any amplitude of the other system: what
    the clocks read says nothing about it. -/
theorem frozen (C : Curved η p l r) (T : Timeless Λ p l P L ψ) (G : Generic Λ η r) (two : ∀ i : ι, ∃ j, i ≠ j) (v : V) :
    (∀ i, p i (ψ v) = 0) ∧ ∀ i j, l i j (ψ v) = 0 := by
  have none : ∀ k m v, ψ (L k m v) = 0 := fun k m v =>
    G (fun k m => ψ (L k m v)) (fun k m => by
      show ψ (L k m v) = - ψ (L m k v)
      rw [← T.spins, ← T.spins, C.clocks.anti k m, Derivation.neg_apply]) (fun i j => left C T i j v) k m
  refine ⟨fun i => ?_, fun i j => by rw [T.spins, none]⟩
  obtain ⟨j, ij⟩ := two i
  have h := DFunLike.congr_fun (C.clocks.turn i j j) (ψ v)
  rw [com_apply, T.steps, T.spins, none, T.spins, none, map_zero, sub_zero, d_self, d_ne ij, zero_smul, sub_zero,
    Derivation.smul_apply, Algebra.smul_def] at h
  have s := C.clocks.sg_sq j
  unfold sg at s
  linear_combination -(algebraMap K B (η j)) * h - p i (ψ v) * s

/-- The same as `Generic` at one reading q. -/
def GenericAt (Λ : K) (η : ι → K) (r : ι → ι → ι → ι → B) (q : B →ₐ[K] K) : Prop := ∀ x : ι → ι → K,
  (∀ k m, x k m = - x m k) → (∀ i j, 2⁻¹ * ∑ k, ∑ m, η k * η m * q (r i j k m) * x k m = Λ * x i j) → ∀ k m, x k m = 0

omit [DecidableEq ι] in
/-- It is enough to look at the readings one by one. Some readings may be left
    out, as long as the others tell all functions apart. -/
theorem generic_of (Q : Set (B →ₐ[K] K)) (apart : ∀ b, (∀ q ∈ Q, q b = 0) → b = 0)
    (h : ∀ q ∈ Q, GenericAt Λ η r q) : Generic Λ η r := fun x anti eq k m => by
  refine apart _ fun q hq => h q hq (fun k m => q (x k m)) (fun k m => ?_) (fun i j => ?_) k m
  · show q (x k m) = - q (x m k)
    rw [anti k m, map_neg]
  · have := congrArg q (eq i j)
    simp only [map_mul, map_sum, AlgHom.commutes, sg] at this
    exact this

/-- An example is a reading where each plane of two axes has a curvature of
    its own, and none of these is Λ. Around a mass the curvature is of this
    kind in the frame of an observer at rest. -/
theorem planes (R : Readings η p l) [CharZero K] {q : B →ₐ[K] K} {c : ι → ι → K}
    (hr : ∀ i j k m, q (r i j k m) = c i j * (d η i k * d η j m - d η i m * d η j k)) (ne : ∀ i j, i ≠ j → c i j ≠ Λ) :
    GenericAt Λ η r q := fun x anti eq i j => by
  by_cases ij : i = j
  · subst ij
    have := anti i i
    linear_combination (2⁻¹ : K) * this + (x i i) * (inv_mul_cancel₀ (two_ne_zero (α := K)))
  have u := R.unit
  have e := eq i j
  have one : ∑ k, ∑ m, η k * η m * (c i j * (d η i k * d η j m)) * x k m = c i j * x i j := by
    rw [sum_eq_single i (fun k _ n => sum_eq_zero fun m _ => by rw [d_ne (Ne.symm n)]; ring) (by simp),
      sum_eq_single j (fun m _ n => by rw [d_ne (Ne.symm n)]; ring) (by simp), d_self, d_self]
    linear_combination (c i j * x i j * (η j * η j)) * u i + (c i j * x i j) * u j
  have two : ∑ k, ∑ m, η k * η m * (c i j * (d η i m * d η j k)) * x k m = - (c i j * x i j) := by
    rw [sum_eq_single j (fun k _ n => sum_eq_zero fun m _ => by rw [d_ne (Ne.symm n)]; ring) (by simp),
      sum_eq_single i (fun m _ n => by rw [d_ne (Ne.symm n)]; ring) (by simp), d_self, d_self, anti j i]
    linear_combination -(c i j * x i j * (η j * η j)) * u i - (c i j * x i j) * u j
  have split : ∑ k, ∑ m, η k * η m * q (r i j k m) * x k m = c i j * x i j + c i j * x i j := by
    simp only [hr, mul_sub, sub_mul, sum_sub_distrib]
    rw [one, two, sub_neg_eq_add]
  rw [split] at e
  have : (c i j - Λ) * x i j = 0 := by
    linear_combination e - (c i j * x i j) * (inv_mul_cancel₀ (two_ne_zero (α := K)))
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (ne i j ij))

#print axioms left
#print axioms frozen
#print axioms generic_of
#print axioms planes
end Frozen
