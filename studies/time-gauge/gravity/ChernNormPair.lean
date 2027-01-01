import ChernDerivative
import ChernNormTensor

/-! # The self-contraction is a positive metric norm

Local Weyl and scalar variations annihilate the response. Testing them
against the actual trace and scalar component removes those components
pointwise, before integration.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 940000

open HJ

/-- The tensor density in the momentum of the integrated label, with
the normalization and index placement of the fixed coordinate frame. -/
def cotangent (z : Q) : Tensor R := (unpack (region.mom z label)).1

private theorem tested (z : Q) (f r : R) :
    avg (f * pair (g z).q (cotangent z) + (unpack (region.mom z label)).2 * r) = 0 := by
  have h := conformal z f r
  rw [pairing_unpack, unpack_pack, Symbol.test, Symbol.contract, pair_mul, pair_comm] at h
  exact h

theorem trace_free (z : Q) : pair (g z).q (cotangent z) = 0 := by
  apply avg_square
  simpa only [mul_zero, add_zero] using tested z (pair (g z).q (cotangent z)) 0

theorem scalar_free (z : Q) : (unpack (region.mom z label)).2 = 0 := by
  apply avg_square
  simpa only [zero_mul, zero_add] using tested z 0 (unpack (region.mom z label)).2

theorem self_value (N : R) (z : Q) :
    (pairAt N (ofLabel label) (ofLabel label)).val z =
      avg ((N*(g z).w) * pair (cotangent z) (both (g z).q (cotangent z))) := by
  rw [pairAt_eval, momentumAt_label, normal_A]
  change pairing (region.mom z label) ((kernel N).A z (region.mom z label)) = _
  rw [kernel_pairing, Symbol.test, Symbol.A_eq, Symbol.contract, Symbol.K, scalar_free,
    zero_mul, add_zero]
  change avg (pair (cotangent z) ((N*(g z).w) •
    (both (g z).q (cotangent z) - (half R * pair (g z).q (cotangent z)) • (g z).q))) = _
  rw [trace_free, mul_zero, zero_smul, sub_zero, pair_mul]

private theorem reciprocal_pos (z : Q) (x : Point) : 0 < eval x (g z).w := by
  have e := congrArg (eval x) (g z).volume
  rw [map_mul, map_one] at e
  exact pos_of_mul_pos_right (by rw [e]; exact one_pos) (g_positive z x).le

private theorem detected (z : Q) (h : region.mom z label ≠ 0) :
    ∃ x : Point, atPoint (cotangent z) x ≠ 0 := by
  by_contra! hn
  have ht : cotangent z = 0 := by
    funext i j
    apply eval_ext
    intro x
    change atPoint (cotangent z) x i j = eval x 0
    rw [hn, Matrix.zero_apply, map_zero]
  have hm : unpack (region.mom z label) = 0 := Prod.ext ht (scalar_free z)
  apply h
  rw [← pack_unpack (region.mom z label), hm]
  exact map_zero packLinear

private theorem contribution_nonneg {N : R} (hn : ∀ x, 0 ≤ eval x N) (z : Q) (x : Point) :
    0 ≤ eval x ((N*(g z).w) * pair (cotangent z) (both (g z).q (cotangent z))) := by
  rw [map_mul, map_mul]
  exact mul_nonneg (mul_nonneg (hn x) (reciprocal_pos z x).le)
    (metric_norm_nonneg z (cotangent z) x)

theorem lapse_nonneg {N : R} (hn : ∀ x, 0 ≤ eval x N) (z : Q) :
    0 ≤ (pairAt N (ofLabel label) (ofLabel label)).val z := by
  rw [self_value]
  let w := (N*(g z).w) * pair (cotangent z) (both (g z).q (cotangent z))
  have h : ∀ x, 0 ≤ eval x w := contribution_nonneg hn z
  by_cases hp : ∃ x, 0 < eval x w
  · obtain ⟨x,hx⟩ := hp
    exact (avg_pos_of_point w h x hx).le
  · push_neg at hp
    have hz : w = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (hp x) (h x)
    change 0 ≤ avg w
    rw [hz, map_zero]

theorem lapse_pos_iff {N : R} (hn : ∀ x, 0 < eval x N) (z : Q) :
    0 < (pairAt N (ofLabel label) (ofLabel label)).val z ↔ region.mom z label ≠ 0 := by
  constructor
  · intro hp hz
    rw [pairAt_eval, momentumAt_label] at hp
    change 0 < pairing (region.mom z label) _ at hp
    rw [hz, map_zero, LinearMap.zero_apply] at hp
    exact (lt_irrefl _ hp)
  · intro h
    obtain ⟨x,hx⟩ := detected z h
    rw [self_value]
    apply avg_pos_of_point _ (contribution_nonneg (fun y => (hn y).le) z) x
    rw [map_mul, map_mul]
    exact mul_pos (mul_pos (hn x) (reciprocal_pos z x)) (metric_norm_pos z _ x hx)

theorem self_nonneg (z : Q) :
    0 ≤ (pairAt 1 (ofLabel label) (ofLabel label)).val z :=
  lapse_nonneg (fun _ => by rw [map_one]; exact zero_le_one) z

theorem self_pos_iff (z : Q) :
    0 < (pairAt 1 (ofLabel label) (ofLabel label)).val z ↔ region.mom z label ≠ 0 :=
  lapse_pos_iff (fun _ => by rw [map_one]; exact one_pos) z

#print axioms trace_free
#print axioms scalar_free
#print axioms self_value
#print axioms lapse_nonneg
#print axioms lapse_pos_iff
#print axioms self_nonneg
#print axioms self_pos_iff
end ADM.Quantum.Chern
