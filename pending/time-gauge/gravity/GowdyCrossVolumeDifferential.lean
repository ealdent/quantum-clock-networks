import GowdyCrossVolumeInverse

/-! # The volume generator acts on both the area and wave data -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real
variable {P C E : ℝ → ℝ} {s a dP dC dE : ℝ}

/-- The derivative of the area energy at fixed wave and area variables. -/
def speed (C k : ℝ) : ℝ := 3/4+C/k^2

theorem speed_pos {B : ℝ} (hB : 0 ≤ B) (k : ℝ) : 0 < speed B k := by
  unfold speed
  positivity

theorem root_equation {P C E s : ℝ} (h : 0 ≤ (P-E)^2+3*C)
    (hs : s = 1 ∨ s = -1) (hk : root P C E s ≠ 0) :
    reducedEnergy P C (root P C E s) = E := by
  rw [energy_equation hk]
  have hd := sq_sqrt h
  unfold polynomial root
  rcases hs with rfl|rfl <;> linear_combination (1/3)*hd

theorem regular_root {P C E s : ℝ} (hC : 0 ≤ C) (hk : root P C E s ≠ 0) :
    0 < (P-E)^2+3*C := by
  by_contra! h
  have hp : P-E = 0 := by nlinarith [sq_nonneg (P-E)]
  exact hk (by simp [root,hp,show C = 0 by nlinarith [sq_nonneg (P-E)]])

/-- An arbitrary variation of the data, including of the new momentum
−E, determines the differential of the volume Hamiltonian. -/
theorem root_differential (hP : HasDerivAt P dP a) (hC : HasDerivAt C dC a)
    (hE : HasDerivAt E dE a) (hc : 0 ≤ C a) (hs : s = 1 ∨ s = -1)
    (hk : root (P a) (C a) (E a) s ≠ 0) :
    HasDerivAt (fun r => root (P r) (C r) (E r) s)
      ((dP-dE+dC/root (P a) (C a) (E a) s) /
        speed (C a) (root (P a) (C a) (E a) s)) a := by
  let K := fun r => root (P r) (C r) (E r) s
  have h := regular_root hc hk
  have hd := ((hP.sub hE).pow 2).add (hC.const_mul 3)
  have hr : DifferentiableAt ℝ K a :=
    (((hP.sub hE).add ((hd.sqrt h.ne').const_mul s)).const_mul (2/3)).differentiableAt
  change K a ≠ 0 at hk
  have h₁ := hr.hasDerivAt
  have h₂ := (hP.sub ((h₁.const_mul 3).div_const 4)).add ((h₁.inv hk).mul hC)
  have he : (fun r => reducedEnergy (P r) (C r) (K r)) =ᶠ[𝓝 a] E := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h),
      hr.continuousAt.eventually_ne hk] with r h' hk'
    exact root_equation (le_of_lt h') hs hk'
  have eq := h₂.unique (hE.congr_of_eventuallyEq he)
  refine h₁.congr_deriv ?_
  apply (eq_div_iff (speed_pos hc _).ne').mpr
  unfold speed
  change deriv K a * (3/4+C a/K a^2) = dP-dE+dC/K a
  rw [Pi.inv_apply] at eq
  field_simp at eq ⊢
  linarith

#print axioms speed_pos
#print axioms root_equation
#print axioms regular_root
#print axioms root_differential

end ADM.Gowdy.Cross.VolumeForm
