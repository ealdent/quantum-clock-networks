import SplitOperator
import ADMKernel
import ADMTorus

/-! # A nonconstant finite-separation check

At any fixed configuration, take the lapse equal to that configuration's
volume density and hold it fixed. The scalar sine probe has a contact-free
quadratic wave whose split kinetic term depends on the first displacement
component through an exact cosine.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

def modeProbe : L := region.linearProbe (pack (0,sn 0))

def modeSquare : Poly L := .mul (.atom modeProbe) (.atom modeProbe)

theorem mode_value (z : Q) :
    region.calculus.val z modeSquare = avg (sn 0 * phi z) ^ 2 := by
  have e : avg (region.read z modeProbe) = avg (sn 0 * phi z) := by
    rw [modeProbe, Region.linearProbe, Region.avg_localPair, Region.read_line]
    change Wheeler.pairing (pack (0,sn 0)) z.val = _
    conv_lhs => rw [← data_eq z]
    rw [pairing_pack, Symbol.test, Symbol.contract, zero_pair, zero_add]
    rfl
  change avg (region.read z modeProbe) * avg (region.read z modeProbe) = _
  rw [e, sq]

theorem mode_momentum (z : Q) : region.mom z modeProbe = pack (0, sn 0) := by
  rw [modeProbe, Region.mom_linearProbe]
  exact project_pack _ (fun _ _ => rfl)

private theorem mode_integral (d : Point) :
    avg (sn 0 * translate d (sn 0)) = Real.cos (d 0) / 2 := by
  have h : avg (sn 0 * cs 0) = 0 := by
    have s := stokes 0 (sn 0 * sn 0)
    simp only [Derivation.leibniz, d_sn, if_true, smul_eq_mul, map_add] at s
    linarith
  have e : sn 0 * translate d (sn 0) =
      Real.cos (d 0) • ((sn 0)^2) + Real.sin (d 0) • (sn 0 * cs 0) := by
    apply eval_ext
    intro x
    simp only [map_add, map_mul, eval_translate, sn_eval, cs_eval, Pi.add_apply,
      Real.sin_add, map_smul, smul_eq_mul, map_pow]
    ring
  have a : avg (sn 0 ^ 2) = 1/2 := by
    have r := congrArg avg (circle 0)
    rw [map_add, avg_one, show avg (cs 0 ^ 2) = 1/2 from Torus.avg_sq] at r
    linarith
  rw [e, map_add, map_smul, map_smul, h, a]
  simp only [smul_eq_mul]
  ring

theorem split_mode (z : Q) (d : Point) :
    region.splitKinetic z (kernel (g z).v) modeSquare d = Real.cos (d 0) / 2 := by
  rw [modeSquare, Region.split_two, mode_momentum]
  let p : Fields J := pack (0, sn 0)
  let r := (kernel (g z).v).A z p
  have hr : r none = (1/2:ℝ) • sn 0 := by
    change (g z).v * half R * (g z).w * sn 0 = _
    rw [mul_right_comm (g z).v, (g z).volume, one_mul]
    exact (Algebra.smul_def _ _).symm
  have e : splitPair d p r = (1/2:ℝ) * (Real.cos (d 0) / 2) := by
    rw [splitPair, Finset.sum_eq_single none]
    · change avg (sn 0 * translate d (r none)) = _
      have a : translate d (r none) = (1/2:ℝ) • translate d (sn 0) := by
        apply eval_ext
        intro x
        rw [hr, eval_translate, map_smul, map_smul, eval_translate]
      rw [a, mul_smul_comm, map_smul, smul_eq_mul, mode_integral]
    · rintro (_ | ⟨i,j⟩) _ h
      · exact (h rfl).elim
      · rw [show p (some (i,j)) = 0 from rfl, zero_mul, map_zero]
    · simp
  change splitPair d p r + splitPair d p r = _
  rw [e]
  ring

theorem split_mode_changes (z : Q) (t : ℝ)
    (ha : -(2 * Real.pi) < t) (hb : t < 2 * Real.pi) (ht : t ≠ 0) :
    region.splitKinetic z (kernel (g z).v) modeSquare (t • axis 0) ≠
      region.splitKinetic z (kernel (g z).v) modeSquare 0 := by
  rw [split_mode, split_mode]
  simp only [Pi.smul_apply, axis, if_true, smul_eq_mul, mul_one, Pi.zero_apply, Real.cos_zero]
  intro h
  exact ht ((Real.cos_eq_one_iff_of_lt_of_lt ha hb).mp (by linarith))

#print axioms mode_value
#print axioms mode_momentum
#print axioms split_mode
#print axioms split_mode_changes
end ADM.Quantum
