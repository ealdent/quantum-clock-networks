import TorusMotionFlowCaps

/-! # Logarithmic control of one clipped shear term -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

namespace FlowCaps
variable {y : TorusAtlas.State} {r J : ℝ} (m : FlowCaps u a D)

def lipConst := m.jacConst*m.B + m.L
def slopeConst := |(-4/c)| * m.C
def termConst := m.C * (m.J^2 * m.B) + 2 * (m.lipConst + 2*a*m.slopeConst)

theorem lip_pos (ha : 0 < a) : 0 ≤ m.lipConst := by
  unfold lipConst jacConst
  have hB := m.Bpos
  have hL := m.Lpos
  positivity

theorem slope_pos : 0 ≤ m.slopeConst := mul_nonneg (abs_nonneg _) m.Cpos

theorem term_pos (ha : 0 < a) : 0 ≤ m.termConst := by
  unfold termConst
  have hB := m.Bpos
  have hc := m.Cpos
  have hl := m.lip_pos ha
  have hs := m.slope_pos
  positivity

/-- Three differences. Clipping costs the distance to the reference,
removing the waves costs the logarithmic slope, and on the remaining
homogeneous slice the Hamiltonian gradient is Lipschitz. -/
theorem speed_error (w : Window u a) (b : WaveBounds u a)
    (hd : d ∈ domain s a) (hz : z ∈ domain s a) (hp : TorusAtlas.Homogeneous.Pure z)
    (hs : d.1 = z.1) (hu : cost u d z ≤ D / exp 1)
    (hJ : |J - 1| ≤ m.jacConst * sqrt (cost u d z))
    (hy : low y = y) (hn : ‖y‖ ≤ 1) :
    |J * clockJet u d y - clockJet u z y| ≤
      m.lipConst * sqrt (cost u d z) + m.slopeConst * Osgood.phi D (cost u d z) := by
  let E := cost u d z
  have h₁ : |(J-1) * clockJet u d y| ≤ (m.jacConst * sqrt E) * m.B := by
    rw [abs_mul]
    exact mul_le_mul hJ (m.clock_abs hd hn) (abs_nonneg _) ((abs_nonneg _).trans hJ)
  have h₂ : |clockJet u d y - clockJet u (low d) y| ≤ m.slopeConst * Osgood.phi D E := by
    rw [clock_diff_low w hd hy,abs_mul,slopeConst,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (m.slope _ hd E (excess_le_cost _ _ _) hu _ hy hn) (abs_nonneg _)
  have hz' : z ∈ compactSet s a := by
    simpa only [pure_low hp] using low_compact hz
  have h₃ : |clockJet u (low d) y - clockJet u z y| ≤ m.L * sqrt E := by
    have hl := (m.lip _ (low_compact hd) _ hz').trans
      (mul_le_mul_of_nonneg_left (b.low_distance hd hp hs) m.Lpos)
    exact ((clockJet u (low d) - clockJet u z).le_of_opNorm_le hl y).trans
      (mul_le_of_le_one_right (mul_nonneg m.Lpos (Real.sqrt_nonneg _)) hn)
  rw [show J * clockJet u d y - clockJet u z y =
      ((J-1) * clockJet u d y + (clockJet u (low d) y - clockJet u z y)) +
        (clockJet u d y - clockJet u (low d) y) by ring]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₃)) h₂)).trans_eq
    (by unfold E lipConst; ring)

theorem axis (w : Window u a) (b : WaveBounds u a)
    (hd : d ∈ domain s a) (hz : z ∈ domain s a) (hp : TorusAtlas.Homogeneous.Pure z)
    (hs : d.1 = z.1) (hu : cost u d z ≤ D / exp 1)
    (hJ : |J - 1| ≤ m.jacConst * sqrt (cost u d z)) (hJ' : |J| ≤ m.J^2)
    (hv : low v = v) (hnv : ‖v‖ ≤ 1) (hy : low y = y) (hny : ‖y‖ ≤ 1)
    (hr : |r| ≤ sqrt (cost u d z)) (hr' : |r| ≤ 2*a) :
    |transportTerm u d z v y r J| ≤ m.termConst * Osgood.phi D (cost u d z) := by
  let E := cost u d z
  let F := Osgood.phi D E
  have hE : 0 ≤ E := b.cost_nonneg hd _
  have hF : E ≤ F := cost_phi hE hu
  have h₁ : |fderiv ℝ (excess u) d v * (J * clockJet u d y)| ≤
      (m.C * F) * (m.J^2 * m.B) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (m.slope _ hd E (excess_le_cost _ _ _) hu _ hv hnv)
      (mul_le_mul hJ' (m.clock_abs hd hny) (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg m.Cpos (hE.trans hF))
  have h₂ : |r * (J * clockJet u d y - clockJet u z y)| ≤
      m.lipConst * F + 2*a * (m.slopeConst * F) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (m.speed_error w b hd hz hp hs hu hJ hy hny)
      (abs_nonneg r)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hr'
      (mul_nonneg m.slope_pos (hE.trans hF)))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hE)).trans hF) (m.lip_pos w.pos)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 2 by norm_num)
  rw [show transportTerm u d z v y r J =
      fderiv ℝ (excess u) d v * (J * clockJet u d y) +
        2 * (r * (J * clockJet u d y - clockJet u z y)) by unfold transportTerm; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2:ℝ),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  exact (add_le_add h₁ h₃).trans_eq (by unfold termConst F E; ring)

#print axioms speed_error
#print axioms axis
end FlowCaps

end ADM.Quantum.Motion
