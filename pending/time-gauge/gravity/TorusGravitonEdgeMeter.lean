import TorusGravitonArray
import TorusGravitonEdge
import TorusGravitonEdgeDevice
import TorusGravitonQuadrature

/-! # One joint meter for the twenty-four physical phase channels -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open AntiWick.Infinite (End)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

/-- The two quadratures are recorded on two distinct physical polarizations. -/
def meter (L : ℕ) (j : Channel) : End :=
  quadrature (tap j.2.2 • shift (sensor j) L)

theorem meter_sa (L : ℕ) (j : Channel) : IsSelfAdjoint (meter L j) := quadrature_sa _

theorem meter_norm (L : ℕ) (j : Channel) : ‖meter L j‖ ≤ 1 := by
  apply quadrature_norm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [ContinuousLinearMap.smul_apply,norm_smul,tap_unit,one_mul]
  exact (shift (sensor j) L).le_of_opNorm_le (shift_norm _ _) y

private theorem scale_commute {A B : End} (hc : Commute A B) (v w : ℂ) :
    Commute (v • A) (w • B) := by
  unfold Commute SemiconjBy
  rw [wave_smul_mul,wave_mul_smul,wave_smul_mul,wave_mul_smul,hc.eq,smul_comm]

private theorem adjoints_commute {A B : End} (hc : Commute A B) :
    Commute A.adjoint B.adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint hc.eq
  change (A.comp B).adjoint = (B.comp A).adjoint at h
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at h
  exact h.symm

/-- Different channels commute for any two taper lengths. -/
theorem meter_distinct {j k : Channel} (h : j ≠ k) (L M : ℕ) :
    Commute (meter L j) (meter M k) := by
  have hn : sensor j ≠ sensor k := sensor_injective.ne h
  have hc := shift_commute hn L M
  have hd := shift_commute_adjoint hn L M
  rw [meter,meter,quadrature,quadrature,map_smulₛₗ,map_smulₛₗ]
  exact scale_commute
    (((scale_commute hc _ _).add_right (scale_commute hd _ _)).add_left
      ((scale_commute (shift_commute_adjoint hn.symm M L).symm _ _).add_right
        (scale_commute (adjoints_commute hc) _ _))) _ _

theorem meter_commute (L : ℕ) :
    Pairwise (fun j k => Commute (meter L j) (meter L k)) :=
  fun _ _ h => meter_distinct h L L

theorem meter_error {y : Sample.Hilbert} (hy : ‖y‖ = 1) (j : Channel) (L : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖meter L j y - ((tap j.2.2 * z).re : ℂ) • y‖^2 ≤
      2 * (1 - (conj z * moment L 1 (unitEntry (sensor j) y.val)).re) := by
  let A := shift (sensor j) L
  let τ := tap j.2.2
  have hτ : ‖τ‖ = 1 := tap_unit _
  have h₁ : ‖(τ • A) y - (τ*z) • y‖ = ‖A y - z • y‖ := by
    rw [ContinuousLinearMap.smul_apply,mul_smul,← smul_sub,norm_smul,hτ,one_mul]
  have h₂ : ‖(τ • A).adjoint y - conj (τ*z) • y‖ = ‖A.adjoint y - conj z • y‖ := by
    rw [map_smulₛₗ,ContinuousLinearMap.smul_apply,map_mul,mul_smul,← smul_sub,
      norm_smul,RCLike.norm_conj,hτ,one_mul]
  refine (quadrature_cost (τ • A) y (τ*z)).trans ?_
  rw [← diff_sq (τ • A) y (τ*z),h₁,h₂,← shift_entry]
  have hR := contraction_residual (A:=A) (shift_norm _ _) hy hz
  have hL := contraction_adjoint (A:=A) (shift_norm _ _) hy hz
  change _ ≤ 2 * (1 - (conj z * ⟪y,A y⟫_ℂ).re)
  linarith only [hR,hL]

theorem meter_povm (L m : ℕ) :
    Sample.IsPOVM (fun k => ArrayMeter.measurement (meter L) m
      ((Fintype.equivFin (ArrayMeter.Outcome Channel m)).symm k)) :=
  ArrayMeter.povm (meter_sa L) (meter_norm L) (meter_commute L) m

theorem meter_bound {y : Sample.Hilbert} {m : ℕ} {η r : ℝ} {p : Parameters}
    (hy : ‖y‖ = 1) (hm : 0 < m) (hη : 0 < η) {L : ℕ}
    (hr : ∀ j, ‖meter L j y - (signature p j : ℂ) • y‖^2 ≤ r)
    {S : Finset (ArrayMeter.Outcome Channel m)}
    (hs : ∀ o, (∀ j, |Sample.raw m (o j) - signature p j| < η) → o ∉ S) :
    Sample.ev y (ArrayMeter.event (meter L) m S) ≤ (24*r + 24/(m:ℝ))/η^2 := by
  refine (ArrayMeter.decoded_bound (meter_sa L) (meter_norm L) (meter_commute L)
    hm hy (signature p) hη hs).trans ?_
  have hc : Fintype.card Channel = 24 := by simp [Channel]
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hr j)
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at he
  rw [hc]
  norm_num only [Nat.cast_ofNat] at he ⊢
  exact div_le_div_of_nonneg_right (add_le_add he le_rfl) (sq_nonneg _)

#print axioms meter_sa
#print axioms meter_norm
#print axioms meter_distinct
#print axioms meter_commute
#print axioms meter_error
#print axioms meter_povm
#print axioms meter_bound

end ADM.Quantum.Osgood.Pair.Edge
