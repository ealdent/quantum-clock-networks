import Kicked
import Sloped
import Mathlib.MeasureTheory.Integral.Prod

/- A free field beside anything else. The rest of the universe has any energy operator `g`, written in the form in which it multiplies. The free field with the momentum `p` adds `p ^ 2`. -/
namespace FreeField
open Kasner MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SFinite ν] {g : Y → ℝ}

/-- The push: the momentum of the free field grows by one. -/
def push : State (ν.prod (volume : Measure ℝ)) →ₗ[ℂ] State (ν.prod (volume : Measure ℝ)) where
  toFun x := ⟨fun q => x (q.1, q.2 + -1), x.2.1.comp (by fun_prop), x.2.2.comp_homeomorph ((Homeomorph.refl Y).prodCongr (Homeomorph.addRight (-1 : ℝ)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The push keeps all products. -/
noncomputable def pushed : State (ν.prod (volume : Measure ℝ)) →ₗᵢ[ℂ] State (ν.prod (volume : Measure ℝ)) :=
  LinearMap.isometryOfInner push fun x y => by
    rw [inner_eq, inner_eq]
    have m : MeasurePreserving ((Homeomorph.refl Y).prodCongr (Homeomorph.addRight (-1 : ℝ))) (ν.prod volume) (ν.prod volume) := (MeasurePreserving.id ν).prod (measurePreserving_add_right volume (-1 : ℝ))
    exact m.integral_comp ((Homeomorph.refl Y).prodCongr (Homeomorph.addRight (-1 : ℝ))).measurableEmbedding (fun q => conj (x q) * y q)

omit [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem cont (cg : Continuous g) : Continuous fun q : Y × ℝ => g q.1 + q.2 ^ 2 := by fun_prop
omit [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem twice : Continuous fun q : Y × ℝ => 2 * q.2 := by fun_prop

/-- A state in which the free field and the rest are not entangled. -/
noncomputable def pair (v : State ν) (u : State (volume : Measure ℝ)) : State (ν.prod (volume : Measure ℝ)) :=
  ⟨fun q => v q.1 * u q.2, (v.2.1.comp continuous_fst).mul (u.2.1.comp continuous_snd), HasCompactSupport.intro (v.2.2.prod u.2.2) fun q hq => by
    by_contra h
    exact hq ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩⟩

theorem phase_pi : phase Real.pi ≠ 1 := by
  unfold phase
  rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

omit [SecondCountableTopology Y] in
/-- The push makes the free field run away. -/
theorem runs (v : State ν) (u : State (volume : Measure ℝ)) (s : ℕ → ℝ) (inf : Tendsto (fun n => |s n|) atTop atTop) :
    Tendsto (fun n => ⟪pair v u, flow (μ := ν.prod (volume : Measure ℝ)) twice (s n) (pair v u)⟫_ℂ) atTop (𝓝 0) := by
  have l := Departs.fades (μ := (volume : Measure ℝ)) (f := fun p : ℝ => 2 * p) (v := fun _ => Real.pi) (d := Real.pi / 2) (by fun_prop) continuous_const (fun p a => by rw [smul_eq_mul]; ring)
    (by rw [show {p : ℝ | phase Real.pi = 1} = ∅ from Set.eq_empty_of_forall_notMem fun _ h => phase_pi h]; exact measure_empty) (w := fun p => conj (u p) * u p) ((Complex.continuous_conj.comp u.2.1).mul u.2.1) u.2.2.mul_left
  have l := (l.comp (tendsto_comap_iff.mpr inf)).const_mul (∫ r, conj (v r) * v r ∂ν)
  rw [mul_zero] at l
  refine l.congr fun n => ?_
  rw [inner_eq, Function.comp_apply, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show conj (v q.1) * v q.1 * (phase (s n * (2 * q.2)) * (conj (u q.2) * u q.2)) = conj (v q.1 * u q.2) * (phase (s n * (2 * q.2)) * (v q.1 * u q.2))
  rw [map_mul]; ring

/-- **One free field beside anything else.** Let the constraint be `g + p ^ 2`, where `p` is the momentum of a free field and `g` any energy of the rest of the universe. Take any state that solves this constraint. Then near every question with two or more "yes" states there is a question that tells time and law, for ever. -/
theorem time (cg : Continuous g) {ψ : State (ν.prod (volume : Measure ℝ)) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (ν.prod (volume : Measure ℝ)), (∀ q, g q.1 + q.2 ^ 2 = 0 → x q = 0) → ψ x = 0) (k : ℕ) :
    Dense {c : Fin (k + 2) → State (ν.prod (volume : Measure ℝ)) | Bare.Tells (flow (cont cg)) LinearIsometry.id ψ c} := by
  have w := world (μ := ν.prod (volume : Measure ℝ)) (cont cg) on
  have thin : (ν.prod (volume : Measure ℝ)) {q | g q.1 + q.2 ^ 2 = 0} = 0 := by
    have := Kasner.thin (ν := ν) (g := fun r => -g r) cg.neg
    refine (congrArg _ (Set.ext fun q => ?_)).trans this
    show g q.1 + q.2 ^ 2 = 0 ↔ -g q.1 - q.2 ^ 2 = 0
    constructor <;> intro h <;> linarith
  -- The rest has a state that is not zero.
  obtain ⟨v, v0⟩ : ∃ v : State ν, v ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push_neg at h; exact ne (LinearMap.ext h)
    obtain ⟨⟨r, p⟩, hq⟩ : ∃ q, x q ≠ 0 := by by_contra h; push_neg at h; exact hx (by rw [show x = 0 from ext h, map_zero])
    refine ⟨⟨fun r => x (r, p), x.2.1.comp (by fun_prop), HasCompactSupport.intro (x.2.2.image continuous_fst) fun r hr => ?_⟩, fun h => hq (congrArg (fun y : State ν => y r) h)⟩
    by_contra h
    exact hr ⟨(r, p), subset_tsupport _ h, rfl⟩
  let u : State (volume : Measure ℝ) := Sloped.hill volume (0 : ℝ)
  have x0 : pair v u ≠ 0 := fun h => by
    obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by by_contra h; push_neg at h; exact v0 (ext h)
    have : v r * u 0 = 0 := congrArg (fun y : State (ν.prod (volume : Measure ℝ)) => y (r, 0)) h
    have hu := Sloped.hill_at (μ := (volume : Measure ℝ)) 0 0 (by rw [dist_self]; norm_num)
    rcases mul_eq_zero.mp this with h | h
    · exact hr h
    · have hz : ‖Sloped.hill (volume : Measure ℝ) (0 : ℝ) (0 : ℝ)‖ = 0 := norm_eq_zero.mpr h
      rw [hz] at hu; norm_num at hu
  refine Kicked.time w (fun x => subset_closure ⟨x, rfl⟩) (Or.inl (long (cont cg) on thin ne)) (S := pushed) (T := fun t => flow twice t) (c := phase) (x := pair v u) (y := push (pair v u)) x0 phase_norm rfl (fun t => ext fun q => ?_) (fun s inf => runs v u s inf) k
  show phase (t * (g q.1 + q.2 ^ 2)) * pair v u (q.1, q.2 + -1) = phase t * (phase (t * (2 * (q.2 + -1))) * (phase (t * (g q.1 + (q.2 + -1) ^ 2)) * pair v u (q.1, q.2 + -1)))
  rw [← mul_assoc, ← mul_assoc, ← phase_add, ← phase_add]
  congr 2; ring

#print axioms runs
#print axioms time
end FreeField
