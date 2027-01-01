import NormalTrace

/-! # The critical index for a three-dimensional spatial slice -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One face of the cube of integer frequencies of sup norm n+1.
Only the modes (n+1,j,k), 0 ≤ j,k ≤ n are needed. -/
abbrev Cone := Σ n : ℕ, Fin (n+1) × Fin (n+1)

def freq (i : Cone) : ℝ := (i.1:ℝ)+1

theorem freq_one (i : Cone) : 1 ≤ freq i := by
  unfold freq
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem critical : ¬ Summable fun i : Cone => 1 / freq i ^ 3 := by
  intro h
  have h' := ((summable_sigma_of_nonneg (f := fun i : Cone => 1 / freq i ^ 3)
    (fun i => by unfold freq; positivity)).mp h).2
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine h'.congr ?_
  intro n
  simp only [freq,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

variable {J : D →ₗ[ℂ] E} {H : Module.End ℂ D} {x : D}
  {A B : Cone → Module.End ℂ D} {R : Cone → E}

/-- If Q on x and on Hx is H⁻¹ and the force on x is H⁻³, the three
weak equations are incompatible. No positivity of H has been used. -/
theorem critical_obstruction (m : ∀ i, Mode J H (A i) (B i) x (R i))
    (hq : Summable fun i => ‖J (A i x)‖^2 / freq i ^ 2)
    (hz : Summable fun i => ‖J (A i (H x))‖^2 / freq i ^ 2)
    (hf : Summable fun i => ‖R i‖^2 / freq i ^ 6) : False := by
  have ht := trace_condition m freq_one (w := fun i => 1 / freq i ^ 2)
    (fun _ => by positivity)
    (hq.congr (fun i => by dsimp; ring))
    (hz.congr (fun i => by dsimp; ring))
    (hf.congr (fun i => by dsimp; ring))
  exact critical (ht.congr (fun i => by dsimp; ring))

/-- Any linear force bounded by the square of the frequency, plus an
H⁻³ remainder, suffices. The remainder need not be a function of the field. -/
theorem elliptic_obstruction (m : ∀ i, Mode J H (A i) (B i) x (R i))
    (hq : Summable fun i => ‖J (A i x)‖^2 / freq i ^ 2)
    (hz : Summable fun i => ‖J (A i (H x))‖^2 / freq i ^ 2)
    {K : ℝ} {d : Cone → ℝ}
    (hb : ∀ i, ‖R i‖^2 ≤ K * freq i ^ 4 * ‖J (A i x)‖^2 + d i)
    (hd : Summable fun i => d i / freq i ^ 6) : False := by
  apply critical_obstruction m hq hz
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((hq.mul_left K).add hd)
  intro i
  have hi : 0 < freq i := lt_of_lt_of_le zero_lt_one (freq_one i)
  refine (div_le_div_of_nonneg_right (hb i) (by positivity : 0 ≤ freq i ^ 6)).trans_eq ?_
  dsimp
  field_simp

#print axioms freq_one
#print axioms critical
#print axioms critical_obstruction
#print axioms elliptic_obstruction
end ADM.Quantum.NormalField
