import HJWeights

/-! # The local sources are compatible at every gradient order

The cubic sum cancels after rotating the three indices. All remaining
mixed terms involve the spatial derivative of an earlier coefficient,
which vanishes. The argument uses arbitrary pairs of lapses.
-/
noncomputable section
namespace ADM.Gradient.System
open Finset DustSeries
variable {P X W : Type} [One P] [AddCommGroup W] [Module ℝ W]
variable (S : System P X W) (c : ℝ) (N M : P)
set_option maxHeartbeats 700000

theorem phase_source (n : ℕ) :
    (∑ i ∈ antidiagonal n, S.g N (S.phase c i.1) (S.source M (S.phase c) i.2)) =
    (∑ i ∈ antidiagonal n, S.g M (S.phase c i.1) (S.source N (S.phase c) i.2)) := by
  cases n with
  | zero =>
    simpa only [Nat.antidiagonal_zero, sum_singleton, source] using
      S.cross N M _ (S.static_phase c 0)
  | succ n =>
    rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ' (f :=
      fun i => S.g M (S.phase c i.1) (S.source N (S.phase c) i.2))]
    simp only [source]
    rw [S.cross N M _ (S.static_phase c (n+1)), S.triple_pair N M (S.phase c) n]

theorem cyclic_A (a b : W) :
    S.A c N (S.g M a b) + S.g N a (S.A c M b) + S.g N b (S.A c M a) =
    S.A c M (S.g N a b) + S.g M a (S.A c N b) + S.g M b (S.A c N a) := by
  have h := S.cyclic N M S.v a b
  rw [S.symmetry M b S.v, S.symmetry N b S.v] at h
  simp only [A, LinearMap.smul_apply, map_smul, ← smul_add]
  rw [h]

def mixed (p : ℕ → W) (n : ℕ) :=
  ∑ i ∈ antidiagonal n, S.g N (p i.1) (S.A c M (p i.2))

theorem cyclic_quad (p : ℕ → W) (n : ℕ) :
    S.A c N (S.quad M p n) + S.mixed c N M p n + S.mixed c N M p n =
    S.A c M (S.quad N p n) + S.mixed c M N p n + S.mixed c M N p n := by
  have h := Finset.sum_congr (s₁ := antidiagonal n) rfl
    (fun i _ => S.cyclic_A c N M (p i.1) (p i.2))
  have hr (N M : P) := swap_sum n (fun i j => S.g N (p i) (S.A c M (p j)))
  simp only [sum_add_distrib, ← hr] at h
  simpa only [quad, mixed, map_sum] using h

theorem mixed_eq (n : ℕ)
    (ih : ∀ j ≤ n, ∀ Y, S.A c Y (S.phase c j) + S.source Y (S.phase c) j = 0) :
    S.mixed c N M (S.phase c) n = S.mixed c M N (S.phase c) n := by
  have e (N M : P) : S.mixed c N M (S.phase c) n =
      -(∑ i ∈ antidiagonal n, S.g N (S.phase c i.1) (S.source M (S.phase c) i.2)) := by
    rw [mixed, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_antidiagonal.mp hi
    rw [eq_neg_of_add_eq_zero_left (ih i.2 (by omega) M), map_neg]
  rw [e, e M N, S.phase_source c N M]

theorem closed (n : ℕ)
    (ih : ∀ j < n, ∀ Y, S.A c Y (S.phase c j) + S.source Y (S.phase c) j = 0) :
    S.A c N (S.source M (S.phase c) n) = S.A c M (S.source N (S.phase c) n) := by
  cases n with
  | zero =>
    simp only [source, A, LinearMap.smul_apply, S.cross N M S.v S.static_v]
  | succ n =>
    have h := S.cyclic_quad c N M (S.phase c) n
    rw [S.mixed_eq c N M n (fun i hi => ih i (Nat.lt_succ_of_le hi))] at h
    exact add_right_cancel (add_right_cancel h)

#print axioms phase_source
#print axioms cyclic_A
#print axioms cyclic_quad
#print axioms closed
end ADM.Gradient.System
