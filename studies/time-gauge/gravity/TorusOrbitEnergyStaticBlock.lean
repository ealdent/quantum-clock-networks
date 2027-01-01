import TorusOrbitEnergyStaticJet

/-! # Uniform physical bounds on the spatial differential -/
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
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

theorem mag_smul (A : Differential) (t : ℝ) (b : Band) :
    magBand (t • A) b = |t| * magBand A b := by
  simp only [magBand,posBand,momBand,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,mul_add]

theorem mag_add (A B : Differential) (b : Band) :
    magBand (A+B) b ≤ magBand A b + magBand B b := by
  simp only [magBand,posBand,momBand,ContinuousLinearMap.add_apply]
  refine (add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_eq ?_
  ring

theorem test_le_mag (A : Differential) (b : Band) (k : Fin 2) :
    |A (0,basisBand b k,0)| ≤ magBand A b ∧ |A (0,0,basisBand b k)| ≤ magBand A b := by
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right (momBand_nonneg A b))
    fin_cases k
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left (posBand_nonneg A b))
  fin_cases k
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem penalty_mag (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (b : Band) :
    magBand (penaltyJet u e d) b ≤ 8 * Real.sqrt (Estatic u e d) / bandFreq b^8 := by
  have hb := bandFreq_pos b
  have hv (x : Coord) (hx : modalMass (thin x) ≤ Estatic u e d) (k : Fin 2) :
      |1/bandFreq b^8 * (2 * bandRead (thin x) b k)| ≤
        2 * Real.sqrt (Estatic u e d) / bandFreq b^8 := by
    rw [abs_mul,abs_of_pos (show 0 < 1 / bandFreq b^8 by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      one_div,inv_mul_eq_div]
    have hk := (band_mass (thin x) b k).trans hx
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hk) (by norm_num)) (by positivity)
  obtain ⟨ha,hb'⟩ := (E_decomp M h hd).2
  unfold magBand posBand momBand
  rw [(penalty_tests M hd b 0).1,(penalty_tests M hd b 1).1,
    (penalty_tests M hd b 0).2,(penalty_tests M hd b 1).2]
  refine (add_le_add (add_le_add (hv _ ha 0) (hv _ ha 1))
    (add_le_add (hv _ hb' 0) (hv _ hb' 1))).trans_eq ?_
  ring

theorem jet_mag (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (b : Band) :
    magBand (staticJet u e d) b ≤ (8+16*L)*bandFreq b^2*Real.sqrt (Estatic u e d) := by
  have hh : staticJet u e d = penaltyJet u e d + (2:ℝ) • staticA u e d := by
    apply ContinuousLinearMap.ext
    intro v
    rw [penaltyJet,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,sub_add_cancel]
  rw [hh]
  refine (mag_add _ _ _).trans ?_
  rw [mag_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : 8 * Real.sqrt (Estatic u e d) / bandFreq b ^ 8 ≤
      8 * bandFreq b ^ 2 * Real.sqrt (Estatic u e d) := by
    refine (div_le_self (by positivity) (one_le_pow₀ (bandFreq_one b))).trans ?_
    rw [mul_right_comm (8:ℝ) _ (Real.sqrt _)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bandFreq_one b))
  exact (add_le_add ((penalty_mag M h hd b).trans h₁)
    (mul_le_mul_of_nonneg_left (static_mag M h hd b) (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

#print axioms mag_smul
#print axioms mag_add
#print axioms test_le_mag
#print axioms penalty_mag
#print axioms jet_mag
end ADM.Quantum.Osgood
