import TorusOrbitEnergyStaticSplit

/-! # Absolute summation of the true clipped Hamiltonian bracket -/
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

def staticRate (c L B J : ℝ) := 4*J^2 * (64*L*|-4/c| + (8+16*L)*B)

theorem staticRate_nn (hL : 0 ≤ L) (hB : 0 ≤ B) (c J : ℝ) : 0 ≤ staticRate c L B J := by
  have hx := abs_nonneg (-4/c)
  unfold staticRate
  positivity

theorem static_band (M : Margin u a e) (h : StaticBounds u a e L)
    (R : StaticRemainder u a e D B) (hj : ClipBound a J)
    (hd : d ∈ domain s a) (hu : Estatic u e d ≤ D / exp 1) (x p : Slots) (b : Band) :
    |bandDar a x p (staticJet u e d) (clockJet u d) b| ≤
      staticRate c L B J * phi D (Estatic u e d) * (1 / bandFreq b ^ 4) := by
  rw [static_split]
  have hj' : 0 ≤ 4 * J ^ 2 := by positivity
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((hj.dar_all _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (penalty_product M h hd hu b) hj'))
    ((hj.dar_all _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (error_product M h hd hu R b) hj'))) ?_)
  unfold staticRate
  exact le_of_eq (by ring)

def siteTotal := 5 + ∑' i, summand i

theorem siteTotal_nn : 0 ≤ siteTotal :=
  add_nonneg (by norm_num) (tsum_nonneg fun i => (summand_pos i).le)

theorem static_sum (M : Margin u a e) (h : StaticBounds u a e L)
    (R : StaticRemainder u a e D B) (hB : 0 ≤ B) (hj : ClipBound a J)
    (hd : d ∈ domain s a) (hu : Estatic u e d ≤ D / exp 1) (x p : Slots) :
    |fullDar a x p (staticJet u e d) (clockJet u d)| ≤
      staticRate c L B J * siteTotal * phi D (Estatic u e d) := by
  have hf := (static_regular M h).summable M.window hd (mem_compactSet hd) x p
  refine le_of_tendsto' (finiteDar_limit hf).abs ?_
  intro S
  rw [← bandTotal_dar,mul_right_comm _ siteTotal]
  have hp := (E_pos M h hd).trans (cost_phi (E_pos M h hd) hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bandFreq S)
    (mul_nonneg (staticRate_nn h.pos.le hB c J) hp))
  rw [bandTotal,bandTotal,mul_add,Finset.mul_sum,Finset.mul_sum]
  exact (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun g _ => static_band M h R hj hd hu x p (.inl g)))
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => static_band M h R hj hd hu x p (.inr i))))

#print axioms static_band
#print axioms static_sum
end ADM.Quantum.Osgood
