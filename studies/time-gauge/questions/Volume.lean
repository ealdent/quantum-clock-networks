import Carrier
import Together
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- The volume of an expanding universe as a real clock. The waves have no energy limit and act on each other directly, and the volume is read with a blur of one wave length. -/
namespace Volume
open Set Complex Fields Steep Abating Falling Together Blurred Carrier
open scoped InnerProductSpace ComplexConjugate

/-- An envelope as wide as the wave length of the expanding universe, `1 + cos` over one period. -/
noncomputable def bell (κ s : ℝ) : ℝ := κ / (2 * Real.pi) * (1 + Real.cos (κ * s))

theorem bell_envelope {κ : ℝ} (k0 : 0 < κ) : Envelope (bell κ) (Real.pi / κ) := by
  have p0 := Real.pi_pos
  refine ⟨by positivity, by unfold bell; fun_prop, fun s => mul_nonneg (by positivity) (by linarith [Real.neg_one_le_cos (κ * s)]), ?_⟩
  have d : ∀ s ∈ uIcc (-(Real.pi / κ)) (Real.pi / κ), HasDerivAt (fun s => κ / (2 * Real.pi) * (s + Real.sin (κ * s) / κ)) (bell κ s) s := fun s _ => by
    have := ((hasDerivAt_id s).add ((((hasDerivAt_id s).const_mul κ).sin).div_const κ)).const_mul (κ / (2 * Real.pi))
    refine this.congr_deriv ?_
    simp only [id, bell, mul_one]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by unfold bell; fun_prop) _ _)]
  have e : κ * (Real.pi / κ) = Real.pi := by field_simp
  have e' : κ * (-(Real.pi / κ)) = -Real.pi := by field_simp
  rw [e, e', Real.sin_neg, Real.sin_pi]; field_simp; ring

/-- Nothing of the contracting part gets through this envelope. -/
theorem bell_leak {κ : ℝ} (k0 : 0 < κ) : leak (bell κ) (Real.pi / κ) κ = 0 := by
  have p0 := Real.pi_pos
  have kc : (κ : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
  have pc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast p0.ne'
  let G : ℝ → ℂ := fun s => κ / (2 * Real.pi) * (exp (2 * I * κ * s) / (2 * I * κ) + exp (3 * I * κ * s) / (6 * I * κ) + exp (I * κ * s) / (2 * I * κ))
  have ex : ∀ (c : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => exp (c * s)) (exp (c * s) * c) s := fun c s => by
    simpa using (((hasDerivAt_id (s : ℂ)).const_mul c).cexp).comp_ofReal
  have d : ∀ s ∈ uIcc (-(Real.pi / κ)) (Real.pi / κ), HasDerivAt G ((bell κ s : ℂ) * exp (2 * (I * κ * s))) s := fun s _ => by
    refine (((((ex (2 * I * κ) s).div_const (2 * I * κ)).add ((ex (3 * I * κ) s).div_const (6 * I * κ))).add ((ex (I * κ) s).div_const (2 * I * κ))).const_mul (κ / (2 * Real.pi) : ℂ)).congr_deriv ?_
    have c : ((Real.cos (κ * s) : ℝ) : ℂ) = (exp (I * κ * s) + exp (-(I * κ * s))) / 2 := by
      rw [ofReal_cos, Complex.cos]; congr 2 <;> · congr 1; push_cast; ring
    have e2 : exp (2 * I * κ * s) = exp (I * κ * s) * exp (I * κ * s) := by rw [← exp_add]; congr 1; ring
    have e2' : exp (2 * (I * κ * s)) = exp (I * κ * s) * exp (I * κ * s) := by rw [← exp_add]; congr 1; ring
    have e3 : exp (3 * I * κ * s) = exp (I * κ * s) * exp (I * κ * s) * exp (I * κ * s) := by rw [← exp_add, ← exp_add]; congr 1; ring
    have e4 : exp (-(I * κ * s)) * exp (I * κ * s) = 1 := by rw [← exp_add]; simp
    unfold bell
    push_cast [c]
    rw [e2, e2', e3]
    generalize exp (I * κ * s) = z at e4 ⊢
    generalize exp (-(I * κ * s)) = z' at e4 ⊢
    field_simp
    linear_combination (-6 * z) * e4
  unfold leak
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by unfold bell; fun_prop) _ _)]
  have s1 : exp (Real.pi * I) = -1 := exp_pi_mul_I
  have s1' : exp (-(Real.pi * I)) = -1 := by rw [exp_neg, s1]; norm_num
  have r : ∀ c : ℂ, c * κ * ((Real.pi / κ : ℝ) : ℂ) = c * Real.pi := fun c => by push_cast; field_simp
  have r' : ∀ c : ℂ, c * κ * ((-(Real.pi / κ) : ℝ) : ℂ) = -(c * Real.pi) := fun c => by push_cast; field_simp
  have t2 : exp (2 * I * Real.pi) = 1 := by rw [show 2 * I * (Real.pi : ℂ) = Real.pi * I + Real.pi * I by ring, exp_add, s1]; norm_num
  have t2' : exp (-(2 * I * Real.pi)) = 1 := by rw [exp_neg, t2, inv_one]
  have t3 : exp (3 * I * Real.pi) = -1 := by rw [show 3 * I * (Real.pi : ℂ) = Real.pi * I + Real.pi * I + Real.pi * I by ring, exp_add, exp_add, s1]; norm_num
  have t3' : exp (-(3 * I * Real.pi)) = -1 := by rw [exp_neg, t3]; norm_num
  have t1 : exp (I * Real.pi) = -1 := by rw [mul_comm, s1]
  have t1' : exp (-(I * Real.pi)) = -1 := by rw [mul_comm, s1']
  simp only [G, r, r', t2, t2', t3, t3', t1, t1', sub_self]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] {p G : ι → Op E} {U L : Op E} {V : Submodule ℂ (ℝ → E)} {c n q a κ : ℝ} {x y : ℝ → E}

/-- What the energy of the waves does to the solution goes to zero. -/
theorem fades (h : Expands V p G U L c n q a) (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) {v : ℝ} (hv : v ∈ Ici a) : ‖K p U n q v (x v)‖ ^ 2 ≤ two p U c n q a (x a) (y a) * v ^ (-(2 * q)) := by
  obtain ⟨A', B', P⟩ := h.pushed t
  refine back (h.v0 hv) (le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (P.second_le hv))
  have := acted_nonneg (p := p) (U := U) (n := n) (q := q) v (y v)
  have := h.mean_nonneg hv (K p U n q v (x v))
  unfold force; unfold acted at *; linarith

/-- **The volume as a real clock.** Let `x, y` be a regular solution of the equation without time, for waves without an energy limit that act on each other directly. Read the volume with a blur, by a packet
    with the wave length of the expanding universe that does not let the contracting part through. Then
    (1) no change of description that keeps these readings can change the history of the waves, except by one constant change of basis, and
    (2) this history obeys Schrödinger's equation, for every wanted precision from some volume on and then for ever. -/
theorem volume (h : Expands V p G U L c n q a) (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) {env : ℝ → ℝ} {w : ℝ} (e : Envelope env w) (no : leak env w κ = 0) :
    ∃ Ψ : C(ℝ, UniformSpace.Completion E), (∀ v, a ≤ v → Ψ v = (x v : UniformSpace.Completion E)) ∧
      (∀ W : C(ℝ, UniformSpace.Completion E) →ₗ[ℂ] C(ℝ, UniformSpace.Completion E), (dial (UniformSpace.Completion E) (e.packet κ)).Keeps W → ∃ T : UniformSpace.Completion E →ₗ[ℂ] UniformSpace.Completion E,
        ∀ r Φ, (dial (UniformSpace.Completion E) (e.packet κ)).get r (W Φ) = T ((dial (UniformSpace.Completion E) (e.packet κ)).get r Φ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T, a ≤ T ∧ ∀ S, T ≤ S → ∀ ψ, Lives V p U κ n q S ψ → ψ S = x S + I • y S →
        ∀ r, S + w ≤ r → ‖(2 : ℂ) • (dial (UniformSpace.Completion E) (e.packet κ)).get r Ψ - (ψ r : UniformSpace.Completion E)‖ ≤ ε := by
  have w0 := e.w0
  have q0 : 0 < q := by linarith [h.q0]
  let j : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have jn : ∀ u, ‖j u‖ = ‖u‖ := fun u => UniformSpace.Completion.norm_coe u
  have cont : ∀ {f f' : ℝ → E}, (∀ s ∈ Ici a, HasDerivWithinAt f (f' s) (Ici a) s) → Continuous fun v => j (f (max v a)) := fun d => by
    have c : ContinuousOn _ (Ici a) := fun s hs => (d s hs).continuousWithinAt
    exact j.continuous.comp (c.comp_continuous (by fun_prop) fun v => mem_Ici.mpr (le_max_right v a))
  have cx := cont t.first
  have cy := cont t.second
  refine ⟨⟨fun v => j (x (max v a)), cx⟩, fun v hv => by simp only [ContinuousMap.coe_mk, max_eq_left hv]; rfl, fun W k => one_history _ k, fun ε ε0 => ?_⟩
  obtain ⟨T₁, h₁, near⟩ := for_ever h t (half_pos ε0)
  have t0 := two_nonneg h (x := x) (y := y)
  set δ := ε / (4 * (|κ| * w + 1)) with hδ
  have B0 : 0 ≤ |κ| * w := by positivity
  have δ0 : 0 < δ := by positivity
  have lim : Filter.Tendsto (fun v : ℝ => two p U c n q a (x a) (y a) * v ^ (-(2 * q))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * q)).const_mul (two p U c n q a (x a) (y a))
  obtain ⟨T₂, h₂⟩ := Filter.eventually_atTop.mp (lim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2)))
  refine ⟨max T₁ T₂, h₁.trans (le_max_left _ _), fun S hS ψ l agree r hr => ?_⟩
  have S1 : T₁ ≤ S := (le_max_left _ _).trans hS
  have S2 : T₂ ≤ S := (le_max_right _ _).trans hS
  have inside : ∀ v ∈ Icc (r - w) (r + w), S ≤ v := fun v hv => by linarith [hv.1]
  have aS : a ≤ S := h₁.trans S1
  have sub : Icc (r - w) (r + w) ⊆ Ici a := fun v hv => aS.trans (inside v hv)
  have m : ∀ v ∈ Icc (r - w) (r + w), max v a = v := fun v hv => max_eq_left (mem_Ici.mp (sub hv))
  have der : ∀ {f f' : ℝ → E}, (∀ s ∈ Ici a, HasDerivWithinAt f (f' s) (Ici a) s) → ∀ v ∈ Icc (r - w) (r + w), HasDerivWithinAt (fun v => j (f (max v a))) (j (f' v)) (Icc (r - w) (r + w)) v := by
    intro f f' d v hv
    have k := ((j.restrictScalars ℝ).hasFDerivAt (x := f v)).comp_hasDerivWithinAt v ((d v (sub hv)).mono sub)
    exact k.congr (fun s hs => by rw [m s hs]; rfl) (by rw [m v hv]; rfl)
  have rm : r ∈ Icc (r - w) (r + w) := ⟨by linarith, by linarith⟩
  have main := shows e (κ := κ) (z := fun v => j (K p U n q v (x v))) (ε := δ) (r := r) cx cy
    (fun v hv => (der t.first v hv).congr_deriv (by simp only [m v hv, map_smul]))
    (fun v hv => (der t.second v hv).congr_deriv (by simp only [m v hv, map_smul, map_neg, map_add]))
    (fun v hv => by
      rw [jn]
      refine (abs_le_of_sq_le_sq' ((fades h t (sub hv)).trans (h₂ v (S2.trans (inside v hv)))) δ0.le).2)
  rw [no, zero_smul, sub_zero] at main
  simp only [m r rm] at main
  have second := near S S1 ψ l agree r (inside r rm)
  have second' : ‖(j (x r) + I • j (y r)) - j (ψ r)‖ ≤ ε / 2 := by rw [← map_smul, ← map_add, ← map_sub, jn]; exact second
  have small : 2 * (|κ| * δ * w) ≤ ε / 2 := by
    have : 2 * (|κ| * δ * w) = ε / 2 * (|κ| * w / (|κ| * w + 1)) := by rw [hδ]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
  calc _ = ‖((2 : ℂ) • (dial (UniformSpace.Completion E) (e.packet κ)).get r ⟨fun v => j (x (max v a)), cx⟩ - (j (x r) + I • j (y r))) + ((j (x r) + I • j (y r)) - j (ψ r))‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add (main.trans small) second')
    _ = ε := by ring

/-- Such a packet exists. Its width is one wave length. -/
theorem exists_packet (k0 : 0 < κ) : ∃ env w, Envelope env w ∧ leak env w κ = 0 ∧ w = Real.pi / κ := ⟨_, _, bell_envelope k0, bell_leak k0, rfl⟩

#print axioms bell_envelope
#print axioms bell_leak
#print axioms fades
#print axioms volume
#print axioms exists_packet
end Volume
