import SliceWeylPulseBase

/-! # Reordering an exponential series on the invariant algebraic domain -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {A B : Module.End ℂ D} {d : ℂ}

/-- Moving one factor across a power, including the sign of the
central term, entirely on the common invariant domain. -/
theorem move (hc : A * B - B * A = d • (1 : Module.End ℂ D))
    (x : D) (n : ℕ) :
    A ((B^(n+1)) x) = (B^(n+1)) (A x) + (((n+1:ℕ):ℂ)*d) • ((B^n) x) := by
  have h (v : D) : A (B v) = B (A v) + d • v := by
    have he := DFunLike.congr_fun hc v
    rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      LinearMap.smul_apply,Module.End.one_apply] at he
    exact sub_eq_iff_eq_add'.mp he
  induction n with
  | zero => simpa using h x
  | succ n ih =>
    rw [pow_succ' B (n+1),Module.End.mul_apply,h,ih,map_add,map_smul,
      Module.End.mul_apply,← Module.End.mul_apply B (B^n),← pow_succ']
    push_cast
    module

theorem step (n : ℕ) (w d : ℂ) :
    coefficient w (n+1) * (((n+1:ℕ):ℂ) * d) = coefficient w n * (w*d) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [coefficient,coefficient,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem choose (z d : ℂ) {n k : ℕ} (hk : k ≤ n) :
    coefficient z n * (d^(n-k) * (n.choose k : ℂ)) =
      coefficient z k * coefficient (z*d) (n-k) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk' : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hg : ((n-k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n-k).factorial_ne_zero
  have he : (n.choose k:ℂ) * (k.factorial:ℂ) * ((n-k).factorial:ℂ) = (n.factorial:ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [coefficient,coefficient,coefficient,mul_pow]
  rw [show z^n = z^k*z^(n-k) from by rw [← pow_add,Nat.add_sub_of_le hk]]
  field_simp
  rw [← he]
  ring

theorem shift (A : Module.End ℂ D) (z d : ℂ) (n : ℕ) :
    coefficient z n • ((A + d • 1)^n) =
      ∑ k ∈ Finset.range (n+1), (coefficient z k * coefficient (z*d) (n-k)) • A^k := by
  rw [((Commute.one_right A).smul_right d).add_pow,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_pow,one_pow,mul_smul_comm,mul_one,← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul ℂ,smul_comm (n.choose k:ℂ),
    smul_smul,smul_smul,mul_assoc,choose z d (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

#print axioms move
#print axioms shift
end ADM.Slice.Tidal.Fock.Pulse.Exchange
