import WickRadiusLadder

noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open ADM.Gowdy.Operator.Spectrum
open ADM.Gowdy.Operator.Spectrum.Occupation (Pattern vector word)

/-!
An exact top-sector amplitude and a lower bound on all powers of the
interaction in the prepared physical vacuum. We use the absolutely convergent
full path expansion at each step, without truncating the other modes.
-/

variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B)

namespace Radius

theorem coord_sum (x : fast e c t) (w : Balanced e) :
    HasSum (fun p : PathIndex e => ⟪prepared e c t w, pathKet e c t B x.val p⟫_ℂ)
      (coord e c t (action e c t B h x).val w) :=
  (paths_summable e c t B h x.val x.property).hasSum.mapL (innerSL ℂ (prepared e c t w))

theorem single_path (x : fixed e) (w : Balanced e) (p : PathIndex e)
    (hp : ⟪prepared e c t w, pathKet e c t B x p⟫_ℂ ≠ 0) :
    coord e c t x p.1 ≠ 0 ∧ dest e p.1 p.2 = w := by
  classical
  rw [pathKet, pathAmp, inner_smul_right,
    orthonormal_iff_ite.mp (prepared_orthonormal e c t)] at hp
  exact ⟨fun hc => hp (by rw [hc, zero_mul, zero_mul]),
    by_contra fun hd => hp (by rw [if_neg (Ne.symm hd), mul_zero])⟩

def stateAt (n : ℕ) : fast e c t :=
  (action e c t B h ^ n) (promote e c t (vacuum e c t))

theorem stateAt_zero : (stateAt e c t B h 0).val = prepared e c t (vacant e) := by
  rw [stateAt, pow_zero]
  rfl

theorem stateAt_step (n : ℕ) :
    stateAt e c t B h (n+1) = action e c t B h (stateAt e c t B h n) := by
  rw [stateAt, pow_succ', Module.End.mul_apply]
  rfl

theorem stateAt_cap (n : ℕ) {w : Balanced e}
    (hw : coord e c t (stateAt e c t B h n).val w ≠ 0) : Capped n w.val := by
  classical
  induction n generalizing w with
  | zero =>
    rw [coord, stateAt_zero, orthonormal_iff_ite.mp (prepared_orthonormal e c t)] at hw
    by_cases he : w = vacant e
    · subst w
      exact fun _ => ⟨le_rfl, le_rfl⟩
    exact (hw (if_neg he)).elim
  | succ n ih =>
    rw [stateAt_step] at hw
    by_contra hn
    apply hw
    apply (coord_sum e c t B h (stateAt e c t B h n) w).unique
    apply hasSum_zero.congr_fun
    intro p
    by_contra hp
    obtain ⟨hc, he⟩ := single_path e c t B _ w p hp
    apply hn
    rw [← he]
    exact dest_cap (ih hc) _

theorem coefficient_step (g : Ordered e) (n : ℕ) :
    coord e c t (stateAt e c t B h (n+1)).val (raised e g (n+1)) =
      coord e c t (stateAt e c t B h n).val (raised e g n) *
        (B g allUp * (√(n+1:ℝ):ℂ)^3) := by
  classical
  let x := stateAt e c t B h n
  let w := raised e g (n+1)
  let p : PathIndex e := (raised e g n, g, allUp, true)
  have hs := coord_sum e c t B h x w
  have ht : ∀ u : PathIndex e, u ≠ p → ⟪prepared e c t w, pathKet e c t B x.val u⟫_ℂ = 0 := by
    intro u hu
    by_contra hn
    obtain ⟨hc, he⟩ := single_path e c t B _ w u hn
    obtain ⟨hw, hl⟩ := forced e g (stateAt_cap e c t B h n hc) he
    exact hu (Prod.ext hw hl)
  rw [stateAt_step, hs.unique (hasSum_single p ht)]
  rw [pathKet, inner_smul_right, orthonormal_iff_ite.mp (prepared_orthonormal e c t),
    if_pos (show w = dest e p.1 p.2 by rw [show w = raised e g (n+1) from rfl, raised]),
    mul_one]
  change coord e c t x.val (raised e g n) *
      (B g allUp * (ladder e g.val true allUp (raised e g n).val : ℂ)) = _
  rw [raised_ladder, Complex.ofReal_pow]

theorem coefficient (g : Ordered e) (n : ℕ) :
    coord e c t (stateAt e c t B h n).val (raised e g n) =
      (B g allUp)^n * (√(n.factorial:ℝ):ℂ)^3 := by
  classical
  induction n with
  | zero =>
    rw [coord, stateAt_zero, raised, orthonormal_iff_ite.mp (prepared_orthonormal e c t)]
    simp
  | succ n ih =>
    rw [coefficient_step, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity), Complex.ofReal_mul, pow_succ (B g allUp)]
    ring

end Radius

theorem vacuum_power_lower (g : Ordered e) (n : ℕ) :
    ‖B g allUp‖^n * (Real.sqrt (n.factorial:ℝ))^3 ≤
      ‖((action e c t B h ^ n) (promote e c t (vacuum e c t))).val‖ := by
  have ht := norm_inner_le_norm (𝕜 := ℂ) (prepared e c t (Radius.raised e g n))
    (Radius.stateAt e c t B h n).val
  rw [← coord, Radius.coefficient, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    (prepared_orthonormal e c t).norm_eq_one, one_mul] at ht
  exact ht

#print axioms Radius.coefficient
#print axioms vacuum_power_lower

end ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
