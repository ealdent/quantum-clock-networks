import TorusQuadraticBridgeOrbit
import TorusOrbitEnergyStaticTail

/-! Frequency cutoffs and a uniform bound on the discarded physical mass
and stiffness. These statements do not restrict the unsampled labels. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open LatticeAtlas (loss loss_pos)
open TorusAtlas (keep keep_apply)
theorem finite_sites (L : ℝ) : {i : Site | siteFreq i ≤ L}.Finite := by
  classical
  have hi : Function.Injective (fun i : Site => idx i 0) := fun _ _ h => congrArg site h
  have h := (LatticeAtlas.reciprocal_sum.comp_injective hi).tendsto_cofinite_zero
  have hp : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (eventually_cofinite.mp (h.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / (max 1 L)^4 by positivity)))).subset ?_
  intro i he
  change ¬ 1 / loss (idx i 0) < 1 / (max 1 L)^4
  exact not_lt.mpr (one_div_le_one_div_of_le (loss_pos _) (pow_le_pow_left₀
    (K_pos _).le ((show siteFreq i ≤ L from he).trans (le_max_right _ _)) 4))

def modes (L : ℝ) : Finset Site := (finite_sites L).toFinset
theorem modes_iff (i : Site) (L : ℝ) : i ∈ modes L ↔ siteFreq i ≤ L :=
  (finite_sites L).mem_toFinset

def trim (L : ℝ) (x : Coord) : Coord := (x.1,keep (modes L) x.2)

theorem tail_sum (L : ℝ) (g : Index → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ K i)
    (hs : ∀ y : Coord, Summable fun i => (g i * coefficient y.2 i)^2)
    {x : Coord} (hx : ‖x.2‖ ≤ a) :
    (∑' i, (g i * coefficient x.2 i)^2) -
      (∑' i, (g i * coefficient (trim L x).2 i)^2) ∈ Icc 0 (tailTotal a * exp (-L)) := by
  let y := trim L x
  have ht := LatticeAtlas.reciprocal_sum.mul_left (tailPrice a * exp (-L))
  have hp (i : Index) :
      (g i * coefficient x.2 i)^2 - (g i * coefficient y.2 i)^2 ∈
        Icc 0 (tailPrice a * exp (-L) * (1/loss i)) := by
    have hh : coefficient y.2 i = if siteFreq (site i) ≤ L then coefficient x.2 i else 0 := by
      simp only [y,trim,coefficient,keep_apply,modes_iff,mul_ite,mul_zero]
    rw [hh]
    split
    · simp only [sub_self,mem_Icc,le_refl,true_and]
      exact mul_nonneg (mul_nonneg (tailPrice_nn _) (Real.exp_pos _).le)
        (one_div_nonneg.mpr (loss_pos _).le)
    next h =>
      have hi : L < K i := lt_of_not_ge h
      rw [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
      have hcoef : |coefficient x.2 i| ≤ exp (-(K i))*a := by
        have hn : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have he : envelope i ≤ exp (-(K i)) := Real.exp_le_exp.mpr (by linarith)
        rw [coefficient,abs_mul,abs_of_pos (envelope_pos _)]
        exact mul_le_mul he ((x.2.norm_coe_le_norm i).trans hx) (abs_nonneg _) (Real.exp_pos _).le
      have hw := weighted_tail (D:=1) le_rfl (Real.exp_pos (-L)) i _ hcoef (by
        rw [lossLog,one_div,← Real.exp_neg,neg_neg,Real.log_exp]
        exact max_le (K_ge_one i) hi.le)
      refine ⟨sq_nonneg _,le_trans ?_ hw⟩
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg i).1
        ((hg i).2.trans (le_self_pow₀ (K_ge_one i) (by decide : (2:ℕ) ≠ 0))) 2) (sq_nonneg _)
  rw [← (hs x).tsum_sub (hs y)]
  refine ⟨tsum_nonneg (fun i => (hp i).1),
    (((hs x).sub (hs y)).tsum_le_tsum (fun i => (hp i).2) ht).trans_eq ?_⟩
  rw [tsum_mul_left,tailTotal]
  ring

theorem tail_mass (L : ℝ) {x : Coord} (hx : ‖x.2‖ ≤ a) :
    physicalMass (weakCoord x) - physicalMass (weakCoord (trim L x)) ∈
      Icc 0 (tailTotal a * exp (-L)) := by
  have hs (y : Coord) : Summable (fun i => (1 * coefficient y.2 i)^2) := by
    simpa only [one_mul] using comoving_sum y
  rw [physicalMass_apply,physicalMass_apply,
    show (trim L x).1 = x.1 from rfl,add_sub_add_left_eq_sub]
  simpa only [one_mul] using tail_sum L (fun _ => 1) (fun i => ⟨zero_le_one,K_ge_one i⟩) hs hx

theorem tail_stiffness (L : ℝ) {x : Coord} (hx : ‖x.2‖ ≤ a) :
    stiffness (weakCoord x) - stiffness (weakCoord (trim L x)) ∈
      Icc 0 (tailTotal a * exp (-L)) := by
  rw [stiffness_value,stiffness_value]
  exact tail_sum L K (fun i => ⟨(K_pos i).le,le_rfl⟩) slope_sum hx

#print axioms finite_sites
#print axioms tail_sum
#print axioms tail_stiffness
#print axioms tail_mass
end ADM.Quantum.Osgood.Quadratic
