import ShapeSectorBase

/-! # Arbitrary-lapse cancellation in the specialized sector

The exact coefficient is affine in the integer index. Its sole root is
the Mellin exponent. The leading term at every prescribed lapse belongs
to the same null submodule, and the remainder begins two grades higher. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem excited_mu (B : Theory) : mu (excited B) 0 1 = 0 := by
  rw [mu,weight,show (excited B).offset = -B.m from rfl]
  push_cast
  ring

theorem excited_coefficient (B : Theory) (j : ℕ) :
    (B.m:ℂ) + Complex.I * (rateH B.c:ℂ) * (4*(j:ℂ)-1) =
      slope (excited B) * ((j:ℂ) - (excited B).α) := by
  rw [← zero_add (slope _ * _),← excited_mu B,← weight_affine,
    excited_base,weight]
  push_cast
  ring

theorem excited_root (B : Theory) (a : ℂ) :
    (B.m:ℂ) + Complex.I * (rateH B.c:ℂ) * (4*a-1) = 0 ↔
      a = Mellin.alpha B.m (rateH B.c) := by
  have h : (rateH B.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.speed
  have e : (B.m:ℂ) + Complex.I * (rateH B.c:ℂ) * (4*a-1) =
      (4 * Complex.I * (rateH B.c:ℂ)) * (a - Mellin.alpha B.m (rateH B.c)) := by
    rw [Mellin.alpha]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hn : (4 * Complex.I * (rateH B.c:ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h
  rw [e,mul_eq_zero,or_iff_right hn,sub_eq_zero]

def excitedTerm (B : Theory) (N : R) : E :=
  fun j => (slope (excited B) * ((j:ℂ)-(excited B).α)) • insertion N j

theorem excited_leading (B : Theory) (N : R) :
    readout (leading B) N (insertion 1) = view (excitedTerm B N) := by
  funext j z
  change (limitNormal B.c B.m (N*sigma z) (insertion 1 j)).val z =
    ((slope (excited B) * ((j:ℂ)-(excited B).α)) • insertion N j).val z
  rw [insertion_leading,excited_coefficient,w_smul]

theorem excited_null (B : Theory) (N : R) : excitedTerm B N ∈ (excited B).null :=
  (excited B).eigen_null (excited_pure B N).mem (slope (excited B))

theorem excited_block (B : Theory) (N : R) : Block (excited B) 0 (excitedTerm B N) := by
  have e : excitedTerm B N = slope (excited B) • shift (excited B).α (insertion N) := by
    funext j
    rw [excitedTerm,Pi.smul_apply,shift_at,smul_smul]
  rw [e]
  exact (excited_pure B N).index.block.scale _

theorem excited_small (B : Theory) (N : R) :
    Small (excited B) 2 (act (B.op N) (insertion 1)) := by
  have h := ((excited_pure B 1).block.leading N (excited_block B N)
    (excited_leading B N)).add (Small.discard (excited_null B N))
  rwa [sub_add_cancel,zero_add] at h

#print axioms excited_root
#print axioms excited_leading
#print axioms excited_null
#print axioms excited_small

end ADM.Quantum.Response.Order.Family
