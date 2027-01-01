import TorusOrbitEnergyCoercive

/-! # The physical tests of the energy are uniformly bounded -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

theorem envelope_lap (i : Index) : (1+K i ^ 2) * envelope i ≤ 3 := by
  rw [add_mul,one_mul]
  have h := exponential_cost (show (0:ℝ) < 1 by norm_num) 2 (K_pos i)
  norm_num [Nat.factorial] at h
  have ht : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : envelope i ≤ Real.exp (-(K i)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith only [h,envelope_small i,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (K i))]

theorem vacuum_jet_limit (hd : d ∈ domain s a) (i : Site) :
    TestsWave (vacuumJet d) i (6 * a + 2 * timeBudget s a * a) := by
  obtain ⟨ht,⟨_,hx⟩,⟨_,hp⟩⟩ := domain_iff.mp hd
  have ha := (abs_nonneg _).trans ht
  have hb := timeBudget_pos s a
  intro k
  have cx : |d.2.1.2 (idx i k)| ≤ a :=
    (d.2.1.2.norm_coe_le_norm _).trans hx
  have cp : |d.2.2.2 (idx i k)| ≤ a :=
    (d.2.2.2.norm_coe_le_norm _).trans hp
  rw [show wave i k = basisBand (.inr i) k from rfl,vacuum_position,vacuum_momentum]
  simp only [lapWeight,bandRead,coefficient,abs_mul,abs_of_pos (envelope_pos _),
    abs_of_pos (inertia_pos _),abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_nonneg (show (0:ℝ) ≤ 1 + siteFreq i ^ 2 by positivity)]
  constructor
  · rw [← mul_assoc, mul_assoc 2,siteFreq_eq i k]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (envelope_lap _) (by norm_num : (0:ℝ) ≤ 2))
      cx (abs_nonneg _) (by norm_num)).trans (by linarith [mul_nonneg hb.le ha])
  refine le_trans ?_ (le_add_of_nonneg_left (show (0:ℝ) ≤ 6*a by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (inertia_bounds hd).1 (by norm_num))
    ((mul_le_of_le_one_left (abs_nonneg _) (envelope_small _)).trans cp)
    (mul_nonneg (envelope_pos _).le (abs_nonneg _)) (by positivity)

theorem vacuum_regular (s : ℝ) (ha : 0 < a) : RegularError s a vacuumEnergy := by
  refine regular_from_box (fun _ _ => vacuumEnergy_smooth.contDiffAt) ⟨6*a+2*timeBudget s a*a,
    ?_,fun _ hd i => vacuum_jet_limit hd i⟩
  have h := timeBudget_pos s a
  positivity

#print axioms vacuum_regular
end ADM.Quantum.Osgood
