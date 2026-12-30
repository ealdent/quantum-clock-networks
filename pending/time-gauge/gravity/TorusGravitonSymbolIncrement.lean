import TorusGravitonSymbolDirection

/-! # The nonlinear increment of the exact Hamiltonian along the selected site -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def difference (u : Atlas s c) (i : Site) (d : ChartState) (t : ℝ) :=
  (-4/c) * u.H (line i d t) - oscillator c i d * t^2

theorem difference_deriv (w : Window u a) (i : Site) (hd : d ∈ domain s a)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (difference u i d) (vacuumRemainder u (line i d t) (direction i d)) t := by
  have hm := (u.analytic_H (w.inside _ (line_mem i hd ht))).differentiableAt.hasFDerivAt
  have hh := (hm.comp_hasDerivAt t (line_deriv i d t)).const_mul (-4/c)
  have hq := ((hasDerivAt_id' t).pow 2).const_mul (oscillator c i d)
  convert hh.sub hq using 1
  rw [vacuumRemainder,ContinuousLinearMap.sub_apply,clockJet,
    ContinuousLinearMap.smul_apply,smul_eq_mul,oscillator_line]
  ring

theorem increment (w : Window u a) :
    ∃ C ≥ (0:ℝ), ∀ i : Site, ∀ d ∈ domain s a,
      |(-4/c) * u.H d - (-4/c) * u.H (freeze i d) - oscillator c i d| ≤
        C * sizeTT d ^ ((5:ℝ)/4) * amplitude i d := by
  obtain ⟨C,hC,h⟩ := rapid_remainder w 0
  refine ⟨C,hC,fun i d hd => ?_⟩
  obtain ⟨t,ht,hv⟩ := exists_hasDerivAt_eq_slope
    (difference u i d) (fun t => vacuumRemainder u (line i d t) (direction i d))
    zero_lt_one (fun t ht => (difference_deriv w i hd ht).continuousAt.continuousWithinAt)
    (fun t ht => difference_deriv w i hd (Ioo_subset_Icc_self ht))
  have ht' := Ioo_subset_Icc_self ht
  simp only [difference,line_one,line_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_one,mul_zero,sub_zero,div_one] at hv
  rw [sub_right_comm,hv.symm]
  refine (direction_bound _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (amplitude_nonneg _ _))
  have he := h _ (line_mem i hd ht') (.inr i)
  rw [Nat.mul_zero,pow_zero,div_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sizeTT_nonneg _) (line_size i d ht') (by norm_num)) hC)

theorem mass_power (hd : d ∈ domain s a) (i : Site) :
    sizeTT d ^ ((5:ℝ)/4) ≤
      (timeBudget s a * vacuumEnergy (weaken (freeze i d))) ^ ((5:ℝ)/8) +
      amplitude i d ^ ((5:ℝ)/4) := by
  have hf : freeze i d ∈ domain s a := by rw [← line_zero]; exact line_mem i hd (by norm_num)
  have hb := comoving_bound hf
  have hv := (comovingSq_pos _).trans hb
  have hs : sizeTT d ^ 2 ≤ timeBudget s a * vacuumEnergy (weaken (freeze i d)) +
      amplitude i d ^ 2 := by
    rw [sizeTT_sq,mass_split i d,amplitude_sq]
    exact add_le_add hb le_rfl
  have hc := (Real.rpow_le_rpow (sq_nonneg _) hs (by norm_num : (0:ℝ) ≤ 5/8)).trans
    (Real.rpow_add_le_add_rpow hv (sq_nonneg _) (by norm_num) (by norm_num))
  rw [← Real.rpow_natCast_mul (sizeTT_nonneg _),← Real.rpow_natCast_mul (amplitude_nonneg _ _),
    show (↑(2:ℕ):ℝ) * (5/8) = 5/4 by norm_num] at hc
  exact hc

#print axioms difference_deriv
#print axioms increment
#print axioms mass_power

end ADM.Quantum.Osgood.Pair
