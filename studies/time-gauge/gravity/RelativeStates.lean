import PhaseSolutions

/-! A subspace of joint solutions, with a relational interpretation.
All lapses and shifts act on all fields in this sector. The rotating
example supplies a section for every real value of the offset. -/
noncomputable section
open Electric Electric.Chart.Integral FieldTest Matrix
namespace TorusSpace.Turning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem kernel_first : fixed *ᵥ first = 0 := by
  rw [fixed_matrix]
  ext i
  simp [first, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem kernel_second : fixed *ᵥ second = 0 := by
  rw [fixed_matrix]
  ext i
  simp [second, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def left (e : chart.Triad) := (integral.clock first).ev e
def right (e : chart.Triad) := (integral.clock second).ev e
def label (e : chart.Triad) := (integral.offset first second).ev e

theorem two_clocks :
    integral.VolumeClock (sector fixed) left ∧ integral.VolumeClock (sector fixed) right :=
  ⟨integral.volume_clock first first_unit (fun _ h => exact_mix kernel_first h),
    integral.volume_clock second second_unit (fun _ h => exact_mix kernel_second h)⟩

theorem labelled {e : chart.Triad} (he : e ∈ sector fixed) (X : Vec R) (f : R) :
    HasDerivAt (fun t : ℝ => label (e + t • (chart.normal f).ev e)) 0 0 ∧
    HasDerivAt (fun t : ℝ => label (e + t • (chart.spatial X).ev e)) 0 0 := by
  have hz := integral.offset_fixed first second X f
    (exact_mix kernel_first he) (exact_mix kernel_second he) first_unit second_unit
  exact ⟨hz.1 ▸ real_line (chart.normal f) (integral.offset first second) e,
         hz.2 ▸ real_line (chart.spatial X) (integral.offset first second) e⟩

def state (k : ℝ) (p : ℝ → ℂ) (e : chart.Triad) := phase k (left e) * p (label e)

theorem solves_all (k : ℝ) (p : ℝ → ℂ) (hp : Differentiable ℝ p) :
    integral.solves (sector fixed) k (state k p) := by
  have h : integral.solves (sector fixed) 0 (fun e => p (label e)) := by
    apply profile _ p hp
    intro e he
    have hz := fun X f => integral.offset_fixed first second X f
      (exact_mix kernel_first he) (exact_mix kernel_second he) first_unit second_unit
    exact ⟨fun f => (hz 0 f).1, fun X => (hz X 0).2⟩
  simpa [state] using shift_solution two_clocks.1 k h

theorem path_sector (d t : ℝ) : path d t ∈ sector fixed := (mem_sector _ _).mpr (fixed_periods _ _)

theorem on_path (k : ℝ) (p : ℝ → ℂ) {d t : ℝ} (h : live d t) :
    state k p (path d t) = phase k t * p d := by
  rw [state, left, label, (readings h).1, (readings h).2.2]

theorem relative (k : ℝ) (p : ℝ → ℂ) {d t : ℝ} (h : live d t) :
    left (path d t) = t ∧ right (path d t) = t + d ∧
    ‖state k p (path d t)‖ = ‖p d‖ := by
  rw [on_path k p h, norm_mul, phase_unit, one_mul]
  exact ⟨(readings h).1,(readings h).2.1,rfl⟩

theorem cover (d : ℝ) : ∃ t, live d t :=
  ⟨max 0 (-d) + 1, live_iff.mpr (by rw [Set.mem_Ioi]; linarith)⟩

theorem faithful (k : ℝ) (p q : ℝ → ℂ) :
    (∀ e ∈ sector fixed, regular e → state k p e = state k q e) ↔ p = q := by
  refine ⟨fun he => ?_, by rintro rfl; exact fun _ _ _ => rfl⟩
  funext d
  obtain ⟨t,h⟩ := cover d
  have h' := he _ (path_sector d t) (regular_path h).1
  rw [on_path k p h, on_path k q h] at h'
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h'

#print axioms two_clocks
#print axioms labelled
#print axioms solves_all
#print axioms relative
#print axioms faithful
end TorusSpace.Turning
