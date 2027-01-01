import SplitWickDomainData
import TorusAtlasProjectDensity

/-! # Completeness of the real tensor Hartley waves on the three-torus -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace Wave Quantum
open Wave.Cube (Frequency cas)
open LocalHessian (sine phase sine_eval)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- A pointwise expression realized by a smooth function orthogonal to f. -/
private def Killed (f : R) (u : Point → ℝ) : Prop :=
  ∃ b : R, (∀ x, eval x b = u x) ∧ avg (f*b) = 0

variable {f : R}

/-- Replace one signed Hartley factor by its contribution to a sine phase.
The two opposite frequencies give the cosine and sine projections separately. -/
private theorem extend_phase (a u : Point → ℝ) (i : Fin 3) (m : ℤ) (r : ℝ)
    (h : ∀ (b : ℝ) (k : ℤ), Killed f
      (fun x => Real.sin (a x + b) * (cas (k * x i) * u x))) :
    Killed f (fun x => Real.sin (a x + m * x i + r) * u x) := by
  obtain ⟨p,hp,ep⟩ := h r m
  obtain ⟨q,hq,eq⟩ := h r (-m)
  obtain ⟨s,hs,es⟩ := h (r + Real.pi/2) m
  obtain ⟨t,ht,et⟩ := h (r + Real.pi/2) (-m)
  refine ⟨(1/2 : ℝ) • ((p+q) + (s-t)),?_,?_⟩
  · intro x
    simp only [map_smul,smul_eq_mul,map_add,map_sub,hp,hq,hs,ht,cas,Int.cast_neg,
      neg_mul,Real.sin_neg,Real.cos_neg,←add_assoc (a x) r,Real.sin_add_pi_div_two]
    rw [show a x + m * x i + r = a x + r + m * x i by ring,
      Real.sin_add (a x + r) (m * x i)]
    ring
  rw [mul_smul_comm,mul_add,mul_add,mul_sub,map_smul,map_add,map_add,map_sub,ep,eq,es,et]
  simp

private theorem kills_sine (h : ∀ k : Frequency, avg (f * wave k) = 0)
    (p : Frequency) (r : ℝ) : avg (f * sine p r) = 0 := by
  have hs : Killed f (fun x => Real.sin (phase p x + r)) := by
    simp only [phase,Fin.sum_univ_three]
    suffices Killed f (fun x => Real.sin
        (0 + p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + r) * 1) by
      simpa only [zero_add,mul_one] using this
    refine extend_phase (fun x => 0 + p 0 * x 0 + p 1 * x 1) (fun _ => 1) 2 (p 2) r ?_
    intro b l
    refine extend_phase (fun x => 0 + p 0 * x 0) (fun x => cas (l * x 2) * 1) 1 (p 1) b ?_
    intro c k
    refine extend_phase (fun _ => 0) (fun x => cas (k * x 1) * (cas (l * x 2) * 1)) 0 (p 0) c ?_
    intro d j
    refine ⟨Real.sin d • wave ![j,k,l],?_,?_⟩
    · intro x
      simp only [map_smul,smul_eq_mul,wave_eval,Cube.wave,Fin.prod_univ_three,
        zero_add,mul_one,mul_assoc]
      rfl
    rw [mul_smul_comm,map_smul,h,smul_zero]
  obtain ⟨b,hb,eb⟩ := hs
  rwa [show sine p r = b from eval_ext fun x => (sine_eval p r x).trans (hb x).symm]

/-- All signed tensor Hartley averages together determine a smooth real field. -/
theorem hartley_complete (h : ∀ k : Frequency, avg (f * wave k) = 0) : f = 0 := by
  apply TorusAtlas.Project.scalar_zero
  intro g hg
  induction hg with
  | one =>
    have e : wave 0 = 1 := by
      apply eval_ext
      intro x
      simp [wave_eval,Cube.wave,cas]
    rw [← e,h]
  | wave p _ r => exact kills_sine h p r
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,zero_add]
  | scale t _ ha => rw [mul_smul_comm,map_smul,ha,smul_zero]

#print axioms hartley_complete
end ADM.SplitWick.Domain
