import TwoScalar

/-! # Independent geometric and matter profiles from one ADM configuration -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (Positive actual generator profileMetric profile_admissible)
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1000000

abbrev bare : Interaction := .const 1

theorem actual_bare (z : Q) :
    actual bare z = region.read z halfDensity := by
  simp [actual,bare,Interaction.const,constR]

def place {g : R} (hg : Positive g) (ψ : R) :=
  config (profileMetric g) ψ (profile_admissible hg)

theorem place_half {h : R} (hp : Positive h) (ψ : R) :
    actual bare (place hp ψ) = h := by
  rw [actual_bare]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g_square (place hp ψ))
  change _ = eval x (det (profileMetric h)) at e
  rw [Half.profile_det,map_mul,map_pow] at e
  have p := g_positive (place hp ψ) x
  have d : eval x (g (place hp ψ)).v = eval x h ^ 2 :=
    (sq_eq_sq₀ p.le (sq_nonneg _)).mp (by rw [pow_two,← pow_mul]; exact e)
  rw [read_halfDensity,d,Real.sqrt_sq (hp x).le]

def Independent (u : Interaction) : Prop :=
  ∀ {h k : R}, Positive h → Positive k →
    ∃ z : Q, actual bare z = h ∧ actual u z = k

theorem quartic_independent (m : ℝ) {c₄ : ℝ} (hk : 0 < c₄) :
    Independent (Interaction.quartic m c₄) := by
  intro h k hh hp
  have hq := ratio_pos hp hh
  have hc : 0 < c₄/24 := by positivity
  let ψ := scalarFor (m^2/2) (c₄/24) (ratio k h)
  refine ⟨place hh ψ,place_half hh ψ,?_⟩
  have hf : phi (place hh ψ) = ψ := rfl
  rw [actual,map_mul,← actual_bare,place_half,Interaction.quartic_val,hf,
    show ψ = scalarFor (m^2/2) (c₄/24) (ratio k h) from rfl,scalar_eval _ hc hq]
  apply eval_ext
  intro x
  rw [map_mul,ratio_at _ hh,mul_div_cancel₀ _ (hh x).ne']

#print axioms actual_bare
#print axioms place_half
#print axioms quartic_independent
end ADM.Quantum.Two
