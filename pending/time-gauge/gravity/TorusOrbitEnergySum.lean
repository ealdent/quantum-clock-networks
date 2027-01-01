import TorusOrbitEnergyLinear

/-! # Uniform size and summability for real Fourier blocks -/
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

def bandSquare (x : Coord) (b : Band) := bandRead x b 0 ^ 2 + bandRead x b 1 ^ 2

def pairSquare (d : ChartState) (b : Band) := bandSquare d.2.1 b + bandSquare d.2.2 b

theorem bandSquare_pos (x : Coord) (b : Band) : 0 ≤ bandSquare x b :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pairSquare_pos (d : ChartState) (b : Band) : 0 ≤ pairSquare d b :=
  add_nonneg (bandSquare_pos _ _) (bandSquare_pos _ _)

theorem bandSq_sum (x : Coord) (R : Finset Site) :
    bandTotal R (bandSquare x) ≤ 2 * physicalMass (weakCoord x) := by
  have h (k : Fin 2) :
      ∑ i ∈ R, coefficient x.2 (idx i k)^2 ≤ ∑' j, coefficient x.2 j ^ 2 := by
    have hj : Function.Injective (fun i => idx i k) :=
      fun _ _ he => congrArg site he
    rw [← Finset.sum_image (f:=fun j => coefficient x.2 j ^ 2) hj.injOn]
    exact (comoving_sum x).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  rw [bandTotal,physicalMass_apply]
  simp [bandSquare,bandRead,Finset.sum_add_distrib]
  linarith only [h 0,h 1,show 0 ≤ ∑ g, (x.1 g)^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _]

theorem pairSq_sum (d : ChartState) (R : Finset Site) :
    bandTotal R (pairSquare d) ≤ 2 * sizeTT d ^ 2 := by
  rw [sizeTT_sq,comovingSq,mul_add]
  refine le_trans ?_ (add_le_add (bandSq_sum _ R) (bandSq_sum _ R))
  simp only [bandTotal,pairSquare,Finset.sum_add_distrib]
  exact le_of_eq (by ring)

theorem bandFreq_one (b : Band) : 1 ≤ bandFreq b := by
  cases b with
  | inl _ => exact le_rfl
  | inr i => exact K_ge_one _

theorem lap_bound (b : Band) : 1 + lapWeight b ≤ 2 * bandFreq b ^ 2 := by
  cases b with
  | inl _ => norm_num [bandFreq,lapWeight]
  | inr i =>
    simp only [bandFreq,lapWeight]
    have h : 1 ≤ siteFreq i := K_ge_one _
    nlinarith

theorem lap_nonneg (b : Band) : 0 ≤ lapWeight b := by
  cases b with
  | inl _ => exact le_rfl
  | inr _ => exact sq_nonneg _

theorem vacuum_jet_growth (hd : d ∈ domain s a) (b : Band) :
    magBand (vacuumJet d) b ≤ (8+4*timeBudget s a) * bandFreq b ^ 2 * sizeTT d := by
  have hp := sizeTT_nonneg d
  have hb := timeBudget_pos s a
  have hj : 1 ≤ bandFreq b ^ 2 := one_le_pow₀ (bandFreq_one b)
  have h₁ (k : Fin 2) : |vacuumJet d (0,basisBand b k,0)| ≤
      2*(2*bandFreq b^2)*sizeTT d := by
    have h := lap_nonneg b
    rw [vacuum_position,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*(1+lapWeight b))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (lap_bound b) (by norm_num))
      (bandRead_size d b k).1 (abs_nonneg _) (by positivity)
  have h₂ (k : Fin 2) : |vacuumJet d (0,0,basisBand b k)| ≤
      2*(timeBudget s a * bandFreq b^2)*sizeTT d := by
    have h := inertia_pos d.1
    rw [vacuum_momentum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*inertia d.1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((inertia_bounds hd).1.trans (le_mul_of_one_le_right hb.le hj)) (by norm_num))
      (bandRead_size d b k).2 (abs_nonneg _) (by positivity)
  rw [magBand,posBand,momBand]
  linarith only [h₁ 0,h₁ 1,h₂ 0,h₂ 1]

#print axioms pairSq_sum
#print axioms vacuum_jet_growth
end ADM.Quantum.Osgood
