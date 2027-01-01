import GowdyVolumeUVChartBase

/-! # The finite time-dependent shear preserves the extended potential

The scale coordinate moves by a sum of squares. Its differential cancels
both the extra momentum term and the full Hamiltonian correction. The map
acts on the momentum coordinate k as the identity and allows it to vary. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Real Back Cross.VolumeMovingForm
open scoped Interval
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 920000
set_option maxRecDepth 3000

variable {ι : Type} [Fintype ι]

def Gbar (ν : ι → ℕ) (b G : ℝ) (Q : ι → ℝ) : ℝ :=
  G + ∑ i, alpha (ν i) b * (Q i)^2 / 2

/-- At fixed time b, change coordinates on the full finite space
`(k,G,Q,P)`, including the conjugate of signed k. -/
def shear (ν : ι → ℕ) (b : ℝ) :
    (ℝ × ℝ × (ι → ℝ) × (ι → ℝ)) ≃ (ℝ × ℝ × (ι → ℝ) × (ι → ℝ)) where
  toFun z := (z.1, Gbar ν b z.2.1 z.2.2.1, z.2.2.1,
    fun i => Pbar z.1 b (ν i) (z.2.2.1 i) (z.2.2.2 i))
  invFun z := (z.1, z.2.1 - ∑ i, alpha (ν i) b * (z.2.2.1 i)^2 / 2, z.2.2.1,
    fun i => z.2.2.2 i - g z.1 b (ν i) * z.2.2.1 i)
  left_inv := by
    rintro ⟨k,G,Q,P⟩
    simp [Gbar, Pbar]
  right_inv := by
    rintro ⟨k,G,Q,P⟩
    simp [Gbar, Pbar]

theorem Gbar_rate (ν : ι → ℕ) {a db dG : ℝ} {b G : ℝ → ℝ}
    {Q : ℝ → ι → ℝ} {dQ : ι → ℝ} (hb : HasDerivAt b db a)
    (hG : HasDerivAt G dG a) (hQ : ∀ i, HasDerivAt (fun t => Q t i) (dQ i) a) :
    HasDerivAt (fun t => Gbar ν (b t) (G t) (Q t))
      (dG + ∑ i, alpha (ν i) (b a) * (Q a i * dQ i - (Q a i)^2 * db / 2)) a := by
  refine hG.fun_add (HasDerivAt.fun_sum fun i _ => ?_)
  refine (((alpha_rate (ν i) hb).fun_mul ((hQ i).pow 2)).div_const 2).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem shear_site {k : ℝ} (hk : k ≠ 0) (b : ℝ) (ν : ℕ) (Q P db dQ : ℝ) :
    P*dQ - scaled k b ν Q P * db =
      Pbar k b ν Q P * dQ - k * (alpha ν b * (Q*dQ - Q^2*db/2)) -
        Hbar k b ν Q (Pbar k b ν Q P) * db := by
  rw [Hbar_eq hk, Pbar, g]
  ring

/-- Equality of the extended canonical one-forms on arbitrary tangent
vectors. Only the value of k is used, so its variation is unrestricted. -/
theorem canonical (ν : ι → ℕ) {k a db dG : ℝ} (hk : k ≠ 0)
    (P : ι → ℝ) {b G : ℝ → ℝ} {Q : ℝ → ι → ℝ} {dQ : ι → ℝ}
    (hb : HasDerivAt b db a) (hG : HasDerivAt G dG a)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (dQ i) a) :
    (∑ i, P i * dQ i) - k*dG -
      (-3*k/4 + ∑ i, scaled k (b a) (ν i) (Q a i) (P i)) * db =
    (∑ i, Pbar k (b a) (ν i) (Q a i) (P i) * dQ i) -
      k * deriv (fun t => Gbar ν (b t) (G t) (Q t)) a -
      (-3*k/4 + ∑ i, Hbar k (b a) (ν i) (Q a i)
        (Pbar k (b a) (ν i) (Q a i) (P i))) * db := by
  rw [(Gbar_rate ν hb hG hQ).deriv]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => shear_site hk (b a) (ν i) (Q a i) (P i) db (dQ i))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  linarith only [hs]

/-- Evaluation on a path with arbitrary k and P, including paths on
which k is not constant. No derivatives of momenta are needed. -/
theorem canonical_path (ν : ι → ℕ) (k : ℝ → ℝ) (P : ℝ → ι → ℝ)
    {a : ℝ} (hk : k a ≠ 0) {b G : ℝ → ℝ} {Q : ℝ → ι → ℝ}
    (hb : DifferentiableAt ℝ b a) (hG : DifferentiableAt ℝ G a)
    (hQ : ∀ i, DifferentiableAt ℝ (fun t => Q t i) a) :
    let R := fun i => Pbar (k a) (b a) (ν i) (Q a i) (P a i)
    (∑ i, P a i * deriv (fun t => Q t i) a) - k a * deriv G a -
      (-3*k a/4 + ∑ i, scaled (k a) (b a) (ν i) (Q a i) (P a i)) * deriv b a =
    (∑ i, R i * deriv (fun t => Q t i) a) -
      k a * deriv (fun t => Gbar ν (b t) (G t) (Q t)) a -
      (-3*k a/4 + ∑ i, Hbar (k a) (b a) (ν i) (Q a i) (R i)) * deriv b a :=
  canonical ν hk (P a) hb.hasDerivAt hG.hasDerivAt (fun i => (hQ i).hasDerivAt)

#print axioms Gbar
#print axioms shear
#print axioms Gbar_rate
#print axioms shear_site
#print axioms canonical
#print axioms canonical_path

end ADM.Gowdy.VolumeUV.Scale
