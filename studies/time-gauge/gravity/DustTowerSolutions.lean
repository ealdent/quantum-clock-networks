import DustTowerMotion
import DustDynamics

/-!
# Unique strong histories and convergence of represented powers

Projection onto a tower is the adjoint of placement in it. It
commutes with differentiation, so uniqueness reduces to the
single-band result, including for arbitrary infinite families.
-/
noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter
open scoped InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def project (i : T.Index) : T.Space B →L[ℂ] B.Space :=
  ContinuousLinearMap.adjoint (T.place B i).toContinuousLinearMap

theorem project_component (i : T.Index) (f : T.Space B) :
    T.project B i f = T.component B i f := by
  apply ext_inner_left ℂ
  intro x
  rw [project, ContinuousLinearMap.adjoint_inner_right]
  exact T.inner_place B i x f

def Solution (f : ℝ → T.Space B) : Prop :=
  ∀ t, HasDerivAt f ((-Complex.I) • T.energy B (f t)) t

theorem component_solution {f : ℝ → T.Space B} (h : T.Solution B f) (i : T.Index) :
    B.Solution (fun s => T.component B i (f s)) := by
  intro t
  have d := ((T.project B i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h t)
  change HasDerivAt (fun s => T.project B i (f s))
    (T.project B i ((-Complex.I) • T.energy B (f t))) t at d
  simp_rw [T.project_component, map_smul, T.component_energy] at d
  exact d

theorem solution_iff (f : ℝ → T.Space B) :
    T.Solution B f ↔ ∀ t, f t = T.evolve B t (f 0) := by
  constructor
  · intro h t
    apply T.ext B
    intro i
    rw [T.component_evolve]
    exact (B.solution_iff _).mp (T.component_solution B h i) t
  · intro h t
    have e : f = (fun s => T.evolve B s (f 0)) := funext h
    rw [e]
    exact T.schrodinger B _ _

theorem ev_initial (v : T.Space B) :
    ∃! f : ℝ → T.Space B, T.Solution B f ∧ f 0 = v := by
  refine ⟨fun s => T.evolve B s v, ⟨fun t => T.schrodinger B t v, ?_⟩, ?_⟩
  · simp only [T.evolve_zero, ContinuousLinearMap.one_apply]
  · rintro f ⟨hf,h⟩
    funext t
    rw [(T.solution_iff B f).mp hf t, h]

private theorem power_of_intertwiner {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (U : W →ₗ[ℂ] E) (A : E →L[ℂ] E)
    (u : ∀ x, U (H x) = A (U x)) (t : ℝ) (x : W) (n : ℕ) :
    ((t • ((-Complex.I) • A))^n) (U x) =
      (-Complex.I * (t : ℂ))^n • U ((H^n) x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have hn : (H^(n+1)) x = H ((H^n) x) := by rw [pow_succ' H]; rfl
    rw [hn, u, pow_succ', ContinuousLinearMap.mul_apply, ih,
      map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ← smul_assoc t (-Complex.I), Complex.real_smul, mul_comm (t : ℂ), smul_smul, pow_succ]

theorem generator_power (t : ℝ) (x : W) (n : ℕ) :
    ((t • T.generator B)^n) (T.encode B x) =
      (-Complex.I * (t : ℂ))^n • T.encode B ((H^n) x) :=
  power_of_intertwiner (T.encode B) (T.energy B) (T.intertwines B) t x n

/-- Every finite partial sum is a linear combination of images of the
    original waves. The convergence holds in the full Hilbert norm. -/
theorem encoded_series (x : W) (t : ℝ) :
    HasSum (fun n : ℕ => (((-Complex.I * (t : ℂ))^n) / (n.factorial : ℂ)) •
      T.encode B ((H^n) x)) (T.evolve B t (T.encode B x)) := by
  let ev := ContinuousLinearMap.apply ℂ (T.Space B) (T.encode B x)
  have d := ev.hasSum (T.series B t)
  refine d.congr_fun fun n => ?_
  symm
  change ((((n.factorial : ℝ)⁻¹) • (t • T.generator B)^n) (T.encode B x)) = _
  rw [ContinuousLinearMap.smul_apply, T.generator_power,
    ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

#print axioms project_component
#print axioms component_solution
#print axioms solution_iff
#print axioms ev_initial
#print axioms generator_power
#print axioms encoded_series
end DustEnergy.Towers
