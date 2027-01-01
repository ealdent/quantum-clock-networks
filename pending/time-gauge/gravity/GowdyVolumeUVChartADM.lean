import GowdyVolumeUVChartForm

/-! # The shear on the polarized ADM Fourier subspace

The same mode variables identify the geometric potential and the
generator of spatial translations. Both identities include the
homogeneous mode. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Real Back Cross.VolumeMovingForm
open scoped Interval
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 920000
set_option maxRecDepth 3000

variable {ι : Type} [Fintype ι]

private theorem qNew_diff (ν : ℕ) {a db dq : ℝ} {b q : ℝ → ℝ}
    (hb : HasDerivAt b db a) (hq : HasDerivAt q dq a) :
    DifferentiableAt ℝ (fun t => qNew ν (b t) (q t)) a := by
  by_cases h : ν = 0
  · simpa only [h, qNew, s, if_true, one_mul] using hq.differentiableAt
  exact ((s_rate h hb).fun_mul hq).differentiableAt

theorem adm_shear (K : Cutoff ι) {k : ℝ} (hk : k ≠ 0) (p dq : Index ι → ℝ)
    (q : ℝ → Index ι → ℝ) {a db dG : ℝ} {b G : ℝ → ℝ} (hb : HasDerivAt b db a)
    (hG : HasDerivAt G dG a) (hq : ∀ i, HasDerivAt (fun t => q t i) (dq i) a) :
    let Q := fun (t : ℝ) i => qNew (K.freq i) (b t) (q t i)
    let R := fun i => Pbar k (b a) (K.freq i) (Q a i) (pNew (K.freq i) (b a) (p i))
    (∫ x in (0:ℝ)..Back.period, K.frame.series p x * K.frame.series dq x) - k*dG -
      (-3*k/4 + 2*π/k * (∫ x in (0:ℝ)..Back.period, kinetic (K.frame.series (q a) x)
      (K.frame.series p x) 0 + exp (b a) ^ 2 * gradient (K.frame.series (q a) x)
      (deriv (K.frame.series (q a)) x) 0)) * db =
    (∑ i, R i * deriv (fun t => Q t i) a) -
      k * deriv (fun t => Gbar K.freq (b t) (G t) (Q t)) a -
      (-3*k/4 + ∑ i, Hbar k (b a) (K.freq i) (Q a i) (R i)) * db := by
  refine (adm_modes K k dG p dq q hb hq).trans ?_
  exact canonical K.freq hk (fun i => pNew (K.freq i) (b a) (p i))
    (Q := fun t i => qNew (K.freq i) (b t) (q t i)) hb hG
    (fun i => (qNew_diff (K.freq i) hb (hq i)).hasDerivAt)

theorem translation_shear (k b : ℝ) (K : Cutoff ι) (q p : Index ι → ℝ) :
    let Q := fun i => qNew (K.freq i) b (q i)
    let R := fun i => Pbar k b (K.freq i) (Q i) (pNew (K.freq i) b (p i))
    (∫ x in (0:ℝ)..Back.period, K.frame.series p x * deriv (K.frame.series q) x) =
      ∑ j, (K.k j : ℝ) * (Q (some (j,true)) * R (some (j,false)) -
        Q (some (j,false)) * R (some (j,true))) := by
  dsimp only
  rw [translation b]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg ((K.k j : ℝ) * ·) (angular_shear k b (K.k j)
    (qNew (K.k j) b (q (some (j,true)))) (qNew (K.k j) b (q (some (j,false))))
    (pNew (K.k j) b (p (some (j,true)))) (pNew (K.k j) b (p (some (j,false))))).symm

#print axioms adm_shear
#print axioms translation_shear

end ADM.Gowdy.VolumeUV.Scale
