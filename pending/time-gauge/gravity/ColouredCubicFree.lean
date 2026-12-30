import ColouredCubicFock
import ColouredCubicAmplitude

/-! # The sharp criterion on the actual Gaussian Hilbert space -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def profile (m a b s : ℝ) (c : ℂ) (p : Pair) : ℂ :=
  c * (amplitude m a b s p : ℂ)

theorem energy_bose (m : ℝ) : Bose (energy m) := by
  constructor
  · intro p
    rw [energy,last_turn,energy]
    simp only [turn]
    ring
  · intro p
    rw [energy,last_swap,energy,Prod.fst_swap,Prod.snd_swap]
    ring

theorem source_bose (m a : ℝ) : Bose (source m a) := by
  constructor
  · intro p
    rw [source,last_turn,source]
    simp only [turn]
    congr 1
    ring
  · intro p
    rw [source,last_swap,source,Prod.fst_swap,Prod.snd_swap]
    congr 1
    ring

theorem profile_bose (m a b s : ℝ) (c : ℂ) : Bose (profile m a b s c) := by
  constructor <;> intro p <;>
    simp only [profile,amplitude,logEnergy,(source_bose m a).1,(energy_bose m).1,
      (source_bose m a).2,(energy_bose m).2]

theorem profile_norm (m a b s : ℝ) (c : ℂ) (p : Pair) :
    ‖profile m a b s c p‖^2 = ‖c‖^2 * amplitude m a b s p ^ 2 := by
  rw [profile,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem profile_summable {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℂ} (hc : c ≠ 0) (s : ℝ) :
    Summable (fun p => ‖profile m a b s c p‖^2) ↔ critical a b s := by
  simp only [profile_norm]
  exact (summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))).trans
    (amplitude_test hm ha hb s)

theorem profile_test {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℂ} (hc : c ≠ 0) (s : ℝ) :
    (∃ ψ : Space, Represents (profile m a b s c) ψ) ↔ critical a b s :=
  (vector_iff (profile_bose _ _ _ _ _)).trans (profile_summable hm ha hb hc s)

theorem free_equation {m : ℝ} (hm : 0 < m) (c : ℂ) (p : Pair) :
    (energy m p:ℂ) * profile m 1 1 0 c p = c * (source m 1 p:ℂ) := by
  rw [profile,mul_left_comm,←Complex.ofReal_mul,free_amplitude hm]

theorem free_divergence {m : ℝ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0) :
    ¬Summable (fun p => ‖profile m 1 1 0 c p‖^2) := by
  rw [profile_summable hm (by norm_num) (by norm_num) hc]
  norm_num [critical]

/-- Failure already on the zero-total-momentum tests, independent of what
the ambient vector does in all other sectors. -/
theorem no_free_vector {m : ℝ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0) :
    ¬∃ ψ : Space, ∀ p, (energy m p:ℂ) * ⟪ket p,ψ⟫_ℂ = 6*c*(source m 1 p:ℂ) := by
  rintro ⟨ψ,he⟩
  refine free_divergence hm hc ((vector_iff (profile_bose _ _ _ _ _)).mp ⟨ψ,?_⟩)
  intro p
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (energy_pos hm p).ne')
  rw [he,mul_left_comm (energy m p:ℂ),free_equation hm,mul_assoc]

/-- The free correction with ρ extra inverse energy powers and s inverse
powers of the logarithm. The endpoint requires strictly more than half
a logarithm in amplitude. -/
theorem weaker_test {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {c : ℂ} (hc : c ≠ 0) (s : ℝ) :
    (∃ ψ : Space, Represents (profile m 1 (1+ρ) s c) ψ) ↔
      1/2 < ρ ∨ ρ = 1/2 ∧ 1/2 < s := by
  rw [profile_test hm (by norm_num) (by positivity) hc,critical]
  exact or_congr (by constructor <;> intro <;> linarith)
    (and_congr (by constructor <;> intro <;> linarith) Iff.rfl)

/-- These inverse energy powers and logarithms act on the unresolved
free correction itself. -/
theorem weaker_profile {m : ℝ} (hm : 0 < m) (ρ s : ℝ) (c : ℂ) (p : Pair) :
    profile m 1 (1+ρ) s c p = profile m 1 1 0 c p *
      ((energy m p ^ (-ρ) * logEnergy m p ^ (-s) : ℝ) : ℂ) := by
  rw [profile,profile,amplitude,amplitude,neg_zero,Real.rpow_zero,mul_one,
    neg_add,Real.rpow_add (energy_pos hm p)]
  push_cast
  ring

theorem weaker_limit {m ρ s : ℝ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0)
    (h : 1/2 < ρ ∨ ρ = 1/2 ∧ 1/2 < s) :
    ∃ ψ : Space, Tendsto (partialWave (profile m 1 (1+ρ) s c)) atTop (𝓝 ψ) ∧
      Represents (profile m 1 (1+ρ) s c) ψ ∧
      ‖ψ‖^2 = 6 * ∑' p, ‖profile m 1 (1+ρ) s c p‖^2 := by
  have hρ : 0 ≤ ρ := by rcases h with e | ⟨e,_⟩ <;> linarith
  exact wave_limit (profile_bose _ _ _ _ _)
    ((vector_iff (profile_bose _ _ _ _ _)).mp ((weaker_test hm hρ hc s).mpr h))

#print axioms profile_test
#print axioms free_equation
#print axioms no_free_vector
#print axioms weaker_test
#print axioms weaker_profile
#print axioms weaker_limit
end ADM.Quantum.HalfFock.ColouredCubic
