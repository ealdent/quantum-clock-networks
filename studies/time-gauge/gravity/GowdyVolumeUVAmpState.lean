import GowdyVolumeUVAmpCoeff
import GowdyVolumeUVAmpSqueezed

/-! # Exact normalized oscillator state for a frequency pair -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

namespace Pair
variable {w a W A : ℝ} (p : Pair w a)

def state (b : ℝ) : Oscillator := squeezed (p.u b) (p.v b)

theorem state_apply (b : ℝ) (j : ℕ) : p.state b j = p.amp b j :=
  squeezed_apply (p.det b) j

theorem state_zero (b : ℝ) : p.state b 0 = p.vac b :=
  (p.state_apply b 0).trans (p.amp_zero b)

theorem state_init : p.state a = ket 0 := by
  apply lp.ext
  funext j
  rw [p.state_apply,p.amp_init,ket_apply]

theorem norm_state (b : ℝ) : ‖p.state b‖ = 1 := norm_squeezed (p.det b)

theorem state_continuous : Continuous p.state :=
  continuous_squeezed (continuous_iff_continuousAt.mpr fun b => (p.du b).continuousAt)
    (continuous_iff_continuousAt.mpr fun b => (p.dv b).continuousAt) p.det

theorem state_hasSum (b : ℝ) : HasSum (fun j : ℕ => p.amp b j • ket j) (p.state b) := by
  refine (lp.hasSum_single ENNReal.ofNat_ne_top (p.state b)).congr_fun ?_
  intro j
  rw [p.state_apply,ket,← lp.single_smul,smul_eq_mul,mul_one]

theorem number_domain (b : ℝ) :
    Summable (fun j : ℕ => (j:ℝ)^2 * ‖p.state b j‖^2) := by
  simpa only [p.state_apply] using p.amp_moment b 2

/-- The image under the number operator as a Hilbert vector. -/
def number (b : ℝ) : Oscillator :=
  (p.vac b * p.ratio b) • geometricPrime (p.ratio b)

theorem number_apply (b : ℝ) (j : ℕ) : p.number b j = (j:ℂ) * p.state b j := by
  rw [number,lp.coeFn_smul,Pi.smul_apply,geometricPrime_apply (p.ratio_lt b),
    smul_eq_mul,p.state_apply,amp]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

theorem norm_number_sq (b : ℝ) :
    ‖p.number b‖^2 = ∑' j : ℕ, (j:ℝ)^2 * ‖p.state b j‖^2 := by
  rw [oscillator_norm_sq]
  refine tsum_congr fun j => ?_
  rw [p.number_apply,norm_mul,Complex.norm_natCast,mul_pow]

theorem ket_inner (b : ℝ) (j : ℕ) : ⟪ket j,p.state b⟫_ℂ = p.amp b j :=
  (coordinate_apply j (p.state b)).trans (p.state_apply b j)

theorem vacuum_inner (b : ℝ) : ⟪ket 0,p.state b⟫_ℂ = p.vac b :=
  (coordinate_apply 0 (p.state b)).trans (p.state_zero b)

theorem inner_state_hasSum (q : Pair W A) (b c : ℝ) :
    HasSum (fun j : ℕ => conj (p.vac b) * q.vac c * (conj (p.ratio b) * q.ratio c)^j)
      ⟪p.state b,q.state c⟫_ℂ :=
  squeezed_inner_hasSum (p.det b) (q.det c)

theorem inner_state_geometric (q : Pair W A) (b c : ℝ) :
    ⟪p.state b,q.state c⟫_ℂ = conj (p.vac b) * q.vac c /
      (1 - conj (p.ratio b) * q.ratio c) := by
  have hz : ‖conj (p.ratio b) * q.ratio c‖ < 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (p.ratio_lt b).le)
      (q.ratio_lt c)
  rw [div_eq_mul_inv]
  exact (p.inner_state_hasSum q b c).unique
    ((hasSum_geometric_of_norm_lt_one hz).mul_left _)

theorem inner_state (q : Pair W A) (b c : ℝ) :
    ⟪p.state b,q.state c⟫_ℂ = (conj (p.u b) * q.u c - conj (p.v b) * q.v c)⁻¹ :=
  inner_squeezed (p.det b) (q.det c)

end Pair

#print axioms Pair.state
#print axioms Pair.state_apply
#print axioms Pair.state_zero
#print axioms Pair.state_init
#print axioms Pair.norm_state
#print axioms Pair.state_continuous
#print axioms Pair.state_hasSum
#print axioms Pair.number_domain
#print axioms Pair.number
#print axioms Pair.number_apply
#print axioms Pair.norm_number_sq
#print axioms Pair.ket_inner
#print axioms Pair.vacuum_inner
#print axioms Pair.inner_state_hasSum
#print axioms Pair.inner_state_geometric
#print axioms Pair.inner_state

end ADM.Gowdy.VolumeUV
