import GowdyCauchyGeometry

/-! Constant initial field and arbitrary periodic canonical momentum in
the polarized Gowdy chart on the positive-area half-plane. -/
noncomputable section
namespace ADM.Gowdy.AxialTrace
open Set Real
open scoped ContDiff
set_option maxHeartbeats 750000

variable {s : ℝ} {u : ℝ → ℝ} {φ γ ψ η : Field}

/-- The momentum is `s * dt φ`. Its first derivative suffices for C² evolution. -/
def data (s : ℝ) (hu : ContDiff ℝ 1 u) : Cauchy.Data where
  g := fun _ => log s
  p := u
  g2 := contDiff_const
  p1 := hu

abbrev Development (s : ℝ) (hu : ContDiff ℝ 1 u) (φ γ : Field) : Prop :=
  Cauchy.Development (data s hu) s (2 * log s) φ γ

theorem circle (s : ℝ) (hu : ContDiff ℝ 1 u) (hp : Function.Periodic u (2 * π)) :
    (data s hu).Circle :=
  ⟨fun _ => rfl, hp⟩

theorem momentum_zero (s : ℝ) (hu : ContDiff ℝ 1 u) : (data s hu).momentum = 0 := by
  simp [Cauchy.Data.momentum, data]

/-- An explicit Cauchy solution and reconstructed periodic potential. -/
theorem develop (hs : 0 < s) (hu : ContDiff ℝ 1 u) (hp : Function.Periodic u (2 * π)) :
    Development s hu ((data s hu).solution s) ((data s hu).gamma s (2 * log s)) :=
  Cauchy.Data.develop (circle s hu hp) (momentum_zero s hu) hs _

/-- Values and both first partial derivatives on the whole initial slice. -/
structure Initial (s : ℝ) (u : ℝ → ℝ) (φ γ : Field) : Prop where
  phi : ∀ x, φ (s,x) = log s
  momentum : ∀ x, s * dt φ (s,x) = u x
  gamma : ∀ x, γ (s,x) = 2 * log s
  dt_phi : ∀ x, dt φ (s,x) = u x / s
  dx_phi : ∀ x, dx φ (s,x) = 0
  dt_gamma : ∀ x, dt γ (s,x) = u x ^ 2 / (2 * s)
  dx_gamma : ∀ x, dx γ (s,x) = 0

variable {hu : ContDiff ℝ 1 u}

theorem initial (hs : 0 < s) (h : Development s hu φ γ) : Initial s u φ γ := by
  have hx (x : ℝ) : dx φ (s,x) = 0 :=
    (h.trace.dx_eq x).trans (deriv_const x (log s))
  have ht (x : ℝ) : dt φ (s,x) = u x / s :=
    (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans (h.trace x).2)
  have hf (x : ℝ) : flux φ (s,x) = 0 := by rw [flux, hx, mul_zero]
  refine ⟨fun x => (h.trace x).1, fun x => (h.trace x).2, ?_, ht, hx, ?_, ?_⟩
  · intro x
    have hi := (h.reduced.potential h.potential.regular).space_difference h.field hs 0 x
    rw [← h.base, ← sub_eq_zero, ← hi]
    simp only [hf, intervalIntegral.integral_zero]
  · intro x
    rw [(h.reduced (s,x) hs).2.1, energy, ht, hx]
    dsimp
    field_simp
    ring
  · intro x
    exact (h.reduced (s,x) hs).2.2.trans (hf x)

theorem time_derivatives (hs : 0 < s) (h : Development s hu φ γ) (x : ℝ) :
    HasDerivAt (fun t => φ (t,x)) (u x / s) s ∧
    HasDerivAt (fun t => γ (t,x)) (u x ^ 2 / (2 * s)) s := by
  rw [← (initial hs h).dt_phi x, ← (initial hs h).dt_gamma x]
  exact ⟨h.field.regular.t (s,x) hs, h.potential.regular.t (s,x) hs⟩

theorem charge_zero (h : Development s hu φ γ) (t : ℝ) (ht : 0 < t) :
    charge φ t = 0 :=
  (periodic_iff_charge h.field.regular h.potential.regular h.reduced h.periodic ht).mp
    (toroidal_iff.mp h.torus).2

theorem curved (hs : 0 < s) (h : Development s hu φ γ)
    {x y : ℝ} (hne : u x ≠ u y) : CurvedSlices φ γ :=
  h.curved_of_variation hs (x := x) (y := y) (Or.inr hne)

theorem unique (hs : 0 < s) (h : Development s hu φ γ) (k : Development s hu ψ η) :
    EqOn φ ψ halfPlane ∧ EqOn γ η halfPlane :=
  h.unique k hs

theorem exists_development (hs : 0 < s) (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u (2 * π)) :
    ∃ φ γ, Development s hu φ γ ∧ Initial s u φ γ := by
  have h := develop hs hu hp
  exact ⟨_, _, h, initial hs h⟩

/-- Smooth periodic momenta give a joint C² vacuum development. Uniqueness is
within the polarized areal chart on the positive half-plane. -/
theorem smooth (hs : 0 < s) (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u (2 * π)) :
    ∃ φ γ, Smooth2 φ ∧ Smooth2 γ ∧ Vacuum φ γ ∧ Toroidal φ γ ∧ Initial s u φ γ ∧
      (∀ t, 0 < t → charge φ t = 0) ∧
      ((∃ x y, u x ≠ u y) → CurvedSlices φ γ) ∧
      ∀ ψ η, Smooth2 ψ → Smooth2 η → Vacuum ψ η → Toroidal ψ η →
        (∀ x, ψ (s,x) = log s ∧ s * dt ψ (s,x) = u x) → η (s,0) = 2 * log s →
        EqOn φ ψ halfPlane ∧ EqOn γ η halfPlane := by
  have h := develop hs (hu.of_le (by simp)) hp
  refine ⟨_, _, h.field, h.potential, h.vacuum, h.torus, initial hs h, charge_zero h, ?_, ?_⟩
  · rintro ⟨x, y, hne⟩
    exact curved hs h hne
  intro ψ η hψ hη hv ht hi hb
  exact unique hs h ⟨hψ, hη, hv, ht, hi, hb⟩

#print axioms data
#print axioms Development
#print axioms circle
#print axioms momentum_zero
#print axioms develop
#print axioms Initial
#print axioms Initial.phi
#print axioms Initial.momentum
#print axioms Initial.gamma
#print axioms Initial.dt_phi
#print axioms Initial.dx_phi
#print axioms Initial.dt_gamma
#print axioms Initial.dx_gamma
#print axioms initial
#print axioms time_derivatives
#print axioms charge_zero
#print axioms curved
#print axioms unique
#print axioms exists_development
#print axioms smooth

end ADM.Gowdy.AxialTrace
