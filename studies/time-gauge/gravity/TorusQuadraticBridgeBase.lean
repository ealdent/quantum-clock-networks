import TorusGravitonEnergy

/-! The positive oscillator energy on the weak chart, with a variable
position mass. The log-scale Hamiltonian multiplier is supplied separately. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open TorusAtlas (weaken)
open scoped ContDiff

def quad (l : ℝ) (y : ChartState) : ℝ :=
  stiffness y.2.1 + l * physicalMass y.2.1 + inertia y.1 * physicalMass y.2.2

theorem quad_smooth (l : ℝ) : ContDiff ℝ 2 (quad l) := by
  have h : ContDiff ℝ 2 (fun y : ChartState => inertia y.1) := by unfold inertia; fun_prop
  exact ((stiffness_smooth.comp contDiff_snd.fst).add
    (contDiff_const.mul (physicalMass_smooth.comp contDiff_snd.fst))).add
      (h.mul (physicalMass_smooth.comp contDiff_snd.snd))

theorem quad_one (y : ChartState) : quad 1 y = vacuumEnergy y := by
  simp only [quad,vacuumEnergy,one_mul,add_comm (stiffness _)]

theorem quad_pos {l : ℝ} (hl : 0 ≤ l) (d : ChartState) : 0 ≤ quad l (weaken d) :=
  add_nonneg (add_nonneg (stiffness_pos _) (mul_nonneg hl (physicalMass_pos _)))
    (mul_nonneg (inertia_pos _).le (physicalMass_pos _))

#print axioms quad_smooth
#print axioms quad_one
#print axioms quad_pos
end ADM.Quantum.Osgood.Quadratic
