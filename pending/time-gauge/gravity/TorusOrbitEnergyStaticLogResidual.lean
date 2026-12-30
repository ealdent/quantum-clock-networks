import TorusOrbitEnergyStaticTime

/-! # A summable uniform remainder at the logarithmic energy scale -/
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
variable {E W : ℝ}

theorem static_superlinear (M : Margin u a e) :
    ∃ R ≥ (0:ℝ), ∀ d ∈ domain s a,
      sizeTT (perturb e d) ^ ((5:ℝ)/4) ≤ R * sizeTT (perturb e d) := by
  obtain ⟨H,hH,h⟩ := radiusTT_bounded s a
  refine ⟨((2*H^8)^((1:ℝ)/8))^2,sq_nonneg _,fun d hd => ?_⟩
  have hk := pow_le_pow_left₀ (radiusTT_nonneg _) (h _ (M.retreat_mem hd)) 8
  rw [radiusTT_pow,retreat_size] at hk
  have hy : radiusTT (perturb e d) ≤ (2*H^8)^((1:ℝ)/8) :=
    Real.rpow_le_rpow (sizeTT_nonneg _) (by linarith only [hk]) (by norm_num)
  rw [← radiusTT_ten,show 10 = 2+8 from rfl,pow_add,radiusTT_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radiusTT_nonneg _) hy 2) (sizeTT_nonneg _)

def StaticRemainder (u : Atlas s c) (a : ℝ) (e : Hom) (D B : ℝ) :=
  ∀ d ∈ domain s a, ∀ b : Band,
    magBand (staticError u e d) b ≤
      B * Real.sqrt (Estatic u e d) * lossLog D (Estatic u e d) / bandFreq b ^ 6

theorem static_log_remainder (M : Margin u a e) (S : StaticScaling u a e)
    (h : StaticBounds u a e L) (hD : 1 ≤ D) :
    ∃ B ≥ 0, StaticRemainder u a e D B := by
  obtain ⟨R,hR,hq⟩ := static_superlinear M
  obtain ⟨F,hF,hf⟩ := static_remainder M S 3
  refine ⟨F * R * Real.sqrt (staticPrice a L),by positivity,fun d hd b => ?_⟩
  refine (hf _ hd b).trans (div_le_div_of_nonneg_right ?_ (pow_nonneg (bandFreq_pos b).le 6))
  refine (mul_le_mul_of_nonneg_left ((hq d hd).trans
    (mul_le_mul_of_nonneg_left (static_size M h hd hD) hR)) hF).trans_eq ?_
  ring

theorem static_modulus (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (hu : Estatic u e d ≤ D/exp 1) :
    Real.sqrt (Estatic u e d) * Real.sqrt (Estatic u e d) * lossLog D (Estatic u e d) =
      phi D (Estatic u e d) := by
  rw [Real.mul_self_sqrt (E_pos M h hd),log_cost (E_pos M h hd) hu]

#print axioms static_superlinear
#print axioms static_log_remainder
#print axioms static_modulus
end ADM.Quantum.Osgood
