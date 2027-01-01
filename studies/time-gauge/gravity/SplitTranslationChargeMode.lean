import SplitTranslationChargeBase

/-! Exact charge of a pair of axial waves on the translated metric stencil. -/
noncomputable section
namespace ADM.Split.TranslationCharge
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode sinMode)
open TraceWave (withMomentum)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {n : ℕ} {k : ℤ} {e : E}

open FlatPair (pol difference)

/-- The centered difference taken at the translated site, exactly as in `movedD`. -/
def movedDiff (u : Cell n → ℝ) (s : Cell n) : ℝ :=
  gain n * (u (s + forward n) - u (s + back n))

theorem movedDiff_mean (u : Cell n → ℝ) : mean n (movedDiff u) = 0 := by
  have he (r : Cell n) : ∑ s, u (s + r) = ∑ s, u s :=
    Equiv.sum_comp (Equiv.addRight r) u
  simp only [mean_eq, movedDiff, ← Finset.mul_sum, sum_sub_distrib, he, sub_self, mul_zero]

private theorem contraction (P : Tensor ℝ) (v g u w : ℝ) :
    (∑ i : I, ∑ j : I, 1/2 * ((v/2 * pol i j + P i j) + (v/2 * pol j i + P j i)) *
      (g * (1/2 * (u * pol i j + u * pol j i) - 1/2 * (w * pol i j + w * pol j i)))) =
      (v + (P 1 1 - P 2 2)) * (g * (u - w)) := by
  simp +decide [pol, Fin.sum_univ_three]
  ring

theorem site (u v : Cell n → ℝ) (P : Tensor ℝ) (s : Cell n) :
    Repeat.read (withMomentum u v P) s (SplitADM.shift e0) =
      (v s + (P 1 1 - P 2 2)) * movedDiff u s := by
  simp only [read_translation, axis_eval, withMomentum, Dispersion.direction, Bool.false_eq_true,
    ↓reduceIte, add_zero, movedDiff]
  exact contraction P (v s) (gain n) (u (s + forward n)) (u (s + back n))

/-- A homogeneous tensor contributes a translated difference of zero mean. -/
theorem Translation.profile (he : Translation n e) (u v : Cell n → ℝ) (P : Tensor ℝ) :
    (grid n e).eval (withMomentum u v P) = mean n (v * movedDiff u) := by
  have hh : (fun s => Repeat.read (withMomentum u v P) s (SplitADM.shift e0)) =
      v * movedDiff u + (P 1 1 - P 2 2) • movedDiff u := by
    funext s
    rw [site, add_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [he.as_mean, hh, map_add, map_smul, movedDiff_mean, smul_zero, add_zero]

private theorem shift_sine (n : ℕ) (k : ℤ) (δ : ℝ) (s : Cell n) :
    sinMode n k δ (s + rot n (eight.steps n)) =
      sinMode n k (δ + 8 * k * mesh n) s := by
  rw [Dispersion.sinMode_shift, Dispersion.sinMode_apply, Dispersion.cosMode_apply,
    Dispersion.sinMode_apply, ← Real.sin_add]
  congr 1
  simp [offset, eight, Near.fixed]
  ring

theorem movedDiff_mode (n : ℕ) (k : ℤ) (δ a : ℝ) :
    movedDiff (a • cosMode n k δ) =
      (-(a * Real.sin (k * mesh n) / mesh n)) • sinMode n k (δ + 8 * k * mesh n) := by
  have eq (u : Cell n → ℝ) (s : Cell n) :
      movedDiff u s = difference r1 0 u (s + rot n (eight.steps n)) := by
    simp only [movedDiff, gain, forward, back, difference, Dispersion.r1_h, add_assoc]
  funext s
  rw [eq, Dispersion.diff_smul, Dispersion.diff_cos, Dispersion.r1_h, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, shift_sine]
  simp only [smul_eq_mul]
  ring

/-- The eight-site translation contributes its full lattice phase. -/
theorem Translation.mode (he : Translation n e) (hk : Nonalias n k) (δ ε a b : ℝ)
    (P : Tensor ℝ) :
    (grid n e).eval (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) =
      -(a * b * Real.sin (k * mesh n) / (2 * mesh n)) *
        Real.sin (δ + 8 * k * mesh n - ε) := by
  rw [he.profile, movedDiff_mode, sinMode, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, Dispersion.phase_pair hk,
    ← Real.cos_neg, show -(ε - (δ + 8 * k * mesh n - Real.pi / 2)) =
      δ + 8 * k * mesh n - ε - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  ring

theorem Translation.charge (he : Translation n e) (hk : Nonalias n k) (δ ε a b : ℝ)
    (P : Tensor ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) =
      -(a * b * Real.sin (k * mesh n) / (2 * mesh n)) *
        Real.sin (δ + 8 * k * mesh n - ε) :=
  (he.quadratic _).trans (he.mode hk δ ε a b P)

#print axioms movedDiff
#print axioms movedDiff_mean
#print axioms site
#print axioms Translation.profile
#print axioms movedDiff_mode
#print axioms Translation.mode
#print axioms Translation.charge

end ADM.Split.TranslationCharge
