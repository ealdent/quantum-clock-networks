import GowdyVolumeUVFieldClock

/-! # Finite branches on histories and the integral of their probabilities -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open MeasureTheory Set
open scoped ENNReal Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem meter_port (n : ℕ) (e : Bool) (X : Book) :
    ∀ᵐ b : ℝ, Binary.port (meter n) e X b = Binary.port (observable b n) e (X b) := by
  filter_upwards [meter_ae n X, Lp.coeFn_smul (Binary.sign e) (meter n X),
    Lp.coeFn_add X (Binary.sign e • meter n X),
    Lp.coeFn_smul (1/2 : ℝ) (X + Binary.sign e • meter n X)] with b ha hb hc hd
  rw [Binary.port_apply, Binary.port_apply, hd, Pi.smul_apply, hc, Pi.add_apply,
    hb, Pi.smul_apply, ha]

theorem meter_branch (N : ℕ) (e : Fin N → Bool) (X : Book) :
    ∀ᵐ b : ℝ, Binary.branch meter N e X b = Binary.branch (observable b) N e (X b) := by
  induction N generalizing X with
  | zero =>
    simp only [Binary.branch, ContinuousLinearMap.one_apply]
    exact ae_of_all _ fun _ => trivial
  | succ N ih =>
    filter_upwards [ih (Fin.init e) (Binary.port (meter N) (e (Fin.last N)) X),
      meter_port N (e (Fin.last N)) X] with b ha hb
    simp only [Binary.branch, ContinuousLinearMap.mul_apply, ha, hb]

private theorem born_ae (N : ℕ) (e : Fin N → Bool) (X : Book) :
    (fun b : ℝ => ‖Binary.branch meter N e X b‖^2) =ᵐ[volume]
      fun b => (instrument b N).born (X b) e := by
  filter_upwards [meter_branch N e X] with b hb
  rw [hb]
  rfl

theorem integrable_born (N : ℕ) (e : Fin N → Bool) (X : Book) :
    Integrable (fun b : ℝ => (instrument b N).born (X b) e) := by
  have h := Lp.memLp (Binary.branch meter N e X)
  exact ((memLp_two_iff_integrable_sq_norm h.1).mp h).congr (born_ae N e X)

theorem meter_born (N : ℕ) (e : Fin N → Bool) (X : Book) :
    (Binary.joint meter N).born X e = ∫ b : ℝ, (instrument b N).born (X b) e :=
  (ArealSum.norm_sq_integral (Binary.branch meter N e X)).trans
    (integral_congr_ae (born_ae N e X))

theorem integrable_mass (N : ℕ) (S : Finset (Fin N → Bool)) (X : Book) :
    Integrable (fun b : ℝ => (instrument b N).mass (X b) S) := by
  unfold Single.Instrument.mass
  exact integrable_finset_sum S fun e _ => integrable_born N e X

theorem meter_mass (N : ℕ) (S : Finset (Fin N → Bool)) (X : Book) :
    (Binary.joint meter N).mass X S = ∫ b : ℝ, (instrument b N).mass (X b) S := by
  simp only [Single.Instrument.mass]
  rw [integral_finset_sum S (fun e _ => integrable_born N e X)]
  exact Finset.sum_congr rfl fun e _ => meter_born N e X

#print axioms meter_port
#print axioms meter_branch
#print axioms integrable_born
#print axioms meter_born
#print axioms integrable_mass
#print axioms meter_mass

end ADM.Gowdy.VolumeUV.Field
