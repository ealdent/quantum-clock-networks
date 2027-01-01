import SignalInfo.Sharp.Curve

/-! Extend the entropy bound continuously to priors with zero coordinates.
The signal matrices stay fixed throughout the approximation. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {p : Fin n → ℝ}

def collision (p : Fin n → ℝ) := ∑ i, p i ^ 2

def cross (p : Fin n → ℝ) (R : Ensemble n E) :=
  ∑ i, ∑ j, if i = j then 0 else p i * p j * root (R.state i) (R.state j)

theorem mixNonnegative (R : Ensemble n E) (hp : ∀ i, 0 ≤ p i) : (R.mix p).PosSemidef := by
  unfold Ensemble.mix
  simp only [Complex.coe_smul]
  exact (sum_nonneg fun i _ => ((R.ps i).smul (hp i)).nonneg).posSemidef

/-- Finite-dimensional Holevo information, allowing zero probabilities. -/
def chi₀ (R : Ensemble n E) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :=
  vNEntropy (mixNonnegative R hp).isHermitian - ∑ i, p i * vNEntropy (R.ps i).isHermitian

theorem chi₀_posPrior (R : Ensemble n E) (hp : ∀ i, 0 < p i) :
    chi₀ R (fun i => (hp i).le) = R.chi hp := rfl

theorem entropySeq [Nonempty E] {X : CMat E} {A : ℕ → CMat E}
    (x : X.PosSemidef) (a : ∀ m, (A m).PosSemidef) (l : Tendsto A atTop (𝓝 X)) :
    Tendsto (fun m => vNEntropy (a m).isHermitian) atTop (𝓝 (vNEntropy x.isHermitian)) := by
  have e {M : CMat E} (b : M.PosSemidef) :
      vNEntropy b.isHermitian = -(cfc (fun t : ℝ => t * Real.log t) M).trace.re := by
    rw [b.isHermitian.cfc_eq]
    change _ = -(inBasis _ _).trace.re
    rw [traceBasis,Complex.ofReal_re]
    rfl
  rw [e x]
  simp_rw [fun k => e (a k)]
  exact (limTrace (limFun l x a _ Real.continuous_mul_log)).neg

theorem priorLimit [Nonempty E] (R : Ensemble n E) (hp : ∀ i, 0 ≤ p i)
    (sp : ∑ i, p i = 1)
    (bound : ∀ q : Fin n → ℝ, ∀ hq : ∀ i, 0 < q i, ∑ i, q i = 1 →
      R.chi hq ≤ h n (collision q + cross q R)) :
    chi₀ R hp ≤ h n (collision p + cross p R) := by
  letI : NeZero n := ⟨by intro z; subst n; simp at sp⟩
  let t (k : ℕ) := 1 / ((k:ℝ)+1)
  let q (k : ℕ) (i : Fin n) := (1-t k) * p i + t k * uniform n i
  have pos (k : ℕ) (i : Fin n) : 0 < q k i := by
    have l : t k ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; simp
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr l) (hp i))
      (mul_pos (by unfold t; positivity) (uniformPos _))
  have sum (k : ℕ) : ∑ i, q k i = 1 := by
    simp only [q,sum_add_distrib,← mul_sum,sp,uniformSum]
    ring
  have lim : Tendsto q atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have lt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub lt).mul (tendsto_const_nhds (x := p i))).add
        (lt.mul (tendsto_const_nhds (x := uniform n i)))
  have cm : Continuous R.mix := by unfold Ensemble.mix; fun_prop
  have ce : Continuous (fun u : Fin n → ℝ => ∑ i, u i * vNEntropy (R.ps i).isHermitian) :=
    by fun_prop
  have cc : Continuous (fun u => collision u + cross u R) := by
    unfold collision cross
    refine Continuous.add (by fun_prop) (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => ?_)
    by_cases d : i = j <;> simp only [d,↓reduceIte] <;> fun_prop
  have ent := entropySeq (mixNonnegative R hp) (fun k => R.mix_pos (pos k))
    ((cm.tendsto p).comp lim)
  exact le_of_tendsto_of_tendsto' (ent.sub ((ce.tendsto p).comp lim))
    (((curveContinuous n).comp cc).tendsto p |>.comp lim) (fun k => bound (q k) (pos k) (sum k))

end SignalRead.Sharp
