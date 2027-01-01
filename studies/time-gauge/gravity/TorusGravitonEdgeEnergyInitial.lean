import TorusGravitonEdgeEnergyGrowth

/-! # Energy of the prescribed input at the actual launch scale

Changing the launch scale in the energy symbol changes just its momentum
weight. The same occupation estimate therefore applies to the same
input vector, without estimating the occupations of its backward image.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Occupation (ModeBound)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Real (exp)
open Noise
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ} {y x₀ : ↥neutral}


open TorusAtlas.Clip (data compact mem_compactSet)
open AntiWick.Infinite.Packet (Labels)

private theorem inertia_at (s : ℝ) (hx : |x| ≤ a) :
    inertia (s+x) ≤ exp (4*a) * inertia s := by
  rw [inertia,inertia,mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [(abs_le.mp hx).1])) (by norm_num)

/-- Pointwise symbol comparison, hence valid on any vector by order. -/
theorem meter_at (w : Window u a) (ρ : TorusQuantum.Width) (β : ScaleTT.Frame)
    (hx : |x| ≤ a) (z : Labels) :
    (meter β ρ w x).value z ≤ exp (4*a) * (meter β ρ w 0).value z := by
  have hh : 1 ≤ exp (4*a) := Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) w.pos.le)
  simp only [meter_value,energy,vacuumEnergy_eval,phasePoint,data,add_zero]
  rw [mul_add,← mul_assoc _ (inertia s)]
  exact add_le_add (le_mul_of_one_le_left
    (add_nonneg (physicalMass_pos _) (stiffness_pos _)) hh)
    (mul_le_mul_of_nonneg_right (inertia_at s hx) (physicalMass_pos _))

theorem launch_compare (w : Window u a) (ρ : TorusQuantum.Width) (β : ScaleTT.Frame)
    (x₀ : ↥neutral) (hx : |x| ≤ a) :
    loadEnergy β ρ w x₀ x ≤ exp (4*a) * loadEnergy β ρ w (clockU β ρ w x x₀) 0 := by
  let y := clockU β ρ w x x₀
  have hb := Noise.ordered (F:=meter β ρ w x) (G:=times (exp (4*a)) (meter β ρ w 0))
    (meter_at w ρ β hx) y.val
  rw [times_mean] at hb
  have he : fockPath β ρ w y 0 = y.val := by
    rw [fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]
  change expect (meter β ρ w x).op y.val ≤
    exp (4*a) * expect (meter β ρ w 0).op (fockPath β ρ w y 0)
  rwa [he]

/-- Compactness of the clipped chart bounds the meter uniformly, even
outside the small-scale regime of the sharper moment calculation. -/
theorem initial_ceiling (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ D ≥ (0:ℝ), ∀ β : ScaleTT.Frame, ∀ y : ↥neutral, ‖y‖ ≤ 1 →
      loadEnergy β ρ w y 0 ≤ D := by
  obtain ⟨C,hC⟩ := (compact s a).exists_bound_of_continuousOn
    vacuumEnergy_smooth.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro β y hy
  have hb : ‖(meter β ρ w 0).op‖ ≤ C := by
    apply Probe.cap_norm
    intro z
    rw [meter_value,energy,← Real.norm_eq_abs]
    exact hC _ (mem_compactSet (Noise.point_mem β ρ w
      (by rw [abs_zero]; exact w.pos.le) z))
  rw [loadEnergy,fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]
  change (⟪y.val,(meter β ρ w 0).op y.val⟫_ℂ).re ≤ max C 0
  have hv : ‖y.val‖ ≤ 1 := hy
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_))
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans
    (((meter β ρ w 0).op.le_opNorm y.val).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hb.trans (le_max_left _ _))))

/-- Uniformity in the occupation cap. This works for every positive scale
unit and for a real bound on the mode means, even without finite support. -/
theorem initial_bound (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ D ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ M : ℝ, 0 ≤ M →
      ∀ y : ↥neutral, ‖y‖ ≤ 1 → (∀ i, ModeBound y.val i M) →
        loadEnergy β ρ w y 0 ≤ D * (M+1) * β.unit ^ ((9:ℝ)/5) := by
  obtain ⟨C,hC,hcap⟩ := initial_ceiling w ρ
  have ha := allowance_positive s
  have hv := vacuumConstant_nonneg s w.pos ρ
  let D := max (2 * vacuumConstant s a ρ) C
  have hD : 0 ≤ D := hC.trans (le_max_right _ _)
  refine ⟨D * allowance s ^ ((9:ℝ)/5),by positivity,?_⟩
  intro β hm M hM y hy hmode
  have hu := β.positive
  have hw : 0 < β.unit * allowance s := mul_pos hu ha
  rw [show D * allowance s ^ ((9:ℝ)/5) * (M+1) * β.unit ^ ((9:ℝ)/5) =
    D * (M+1) * (β.unit * allowance s) ^ ((9:ℝ)/5) by
      rw [Real.mul_rpow hu.le ha.le]; ring]
  by_cases hs : β.unit * allowance s ≤ 1
  · have hi := (inputMoments_of_modes hM hmode).initial w ρ hm hs
    rw [Submodule.norm_coe] at hi
    have hm' : 1 + ‖y‖^2 + M ≤ 2 * (M+1) := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2,hM]
    refine hi.trans ?_
    rw [mul_right_comm (vacuumConstant s a ρ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left hm' hv).trans ?_
    rw [← mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hp : 1 ≤ (β.unit * allowance s) ^ ((9:ℝ)/5) :=
      Real.one_le_rpow (le_of_not_ge hs) (by norm_num)
    exact (hcap β y hy).trans ((show C ≤ D from le_max_right _ _).trans
      ((le_mul_of_one_le_right hD (by linarith only [hM] : 1 ≤ M+1)).trans
        (le_mul_of_one_le_right (by positivity) hp)))

#print axioms meter_at
#print axioms launch_compare
#print axioms initial_ceiling
#print axioms initial_bound

end ADM.Quantum.Osgood.Pair.Edge
