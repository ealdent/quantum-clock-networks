import ColouredCubicFree

/-! # Dividing arbitrary Hilbert data by the free three-particle energy -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


theorem create_commute (k l : Label) (p : P) :
    create k (create l p) = create l (create k p) := by
  simp only [create,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add]
  rw [Oscillator.rise_commute (cosine k) (cosine l),
      Oscillator.rise_commute (cosine k) (sine l),
      Oscillator.rise_commute (sine k) (cosine l),
      Oscillator.rise_commute (sine k) (sine l)]
  abel

theorem ket_bose : Bose ket := by
  constructor
  · intro p
    rw [ket,ket,last_turn]
    simp only [turn]
    rw [create_commute (last p) p.1,create_commute p.2 p.1]
  · intro p
    rw [ket,ket,last_swap,Prod.fst_swap,Prod.snd_swap,create_commute p.2]

def component (ψ : Space) (p : Pair) : ℂ := ⟪ket p,ψ⟫_ℂ / 6

theorem component_bose (ψ : Space) : Bose (component ψ) := by
  constructor <;> intro p <;> simp only [component,ket_bose.1,ket_bose.2]

theorem component_summable (ψ : Space) : Summable (fun p => ‖component ψ p‖^2) := by
  apply (vector_iff (component_bose ψ)).mp
  exact ⟨ψ,fun p => by rw [component]; ring⟩

theorem energy_gap {m : ℝ} (hm : 0 < m) (p : Pair) : m ≤ energy m p := by
  have h (k : Label) : m ≤ omega m k :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  rw [energy]
  linarith only [h p.1,h p.2,h (last p),hm]

/-- This needs only the component in the tested sector. -/
theorem divide {m : ℝ} (hm : 0 < m) (ψ : Space) :
    ∃ χ : Space, ∀ p : Pair, (energy m p:ℂ) * ⟪ket p,χ⟫_ℂ = ⟪ket p,ψ⟫_ℂ := by
  let A (p : Pair) := component ψ p / (energy m p:ℂ)
  have ha : Bose A := by
    constructor <;> intro p <;>
      simp only [A,(component_bose ψ).1,(component_bose ψ).2,(energy_bose m).1,(energy_bose m).2]
  have hs : Summable (fun p => ‖A p‖^2) := by
    apply ((component_summable ψ).mul_left (m⁻¹^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro p
    rw [←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold A
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (energy_pos hm p),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (energy_gap hm p)
  obtain ⟨χ,e⟩ := (vector_iff ha).mpr hs
  refine ⟨χ,fun p => ?_⟩
  have hn := Complex.ofReal_ne_zero.mpr (energy_pos hm p).ne'
  rw [e]
  unfold A component
  field_simp

theorem profile_step {m : ℝ} (hm : 0 < m) (a b s : ℝ) (c : ℂ) (p : Pair) :
    (energy m p:ℂ) * profile m a (b+1) s c p = profile m a b s c p := by
  rw [profile,profile,mul_left_comm,←Complex.ofReal_mul,amplitude,amplitude,neg_add,
    Real.rpow_add (energy_pos hm _),Real.rpow_neg_one]
  have hn := (energy_pos hm p).ne'
  congr 2
  field_simp

/-- A single integrated weak equation between two Hilbert vectors forces
the source divided by energy to be represented in that same Hilbert space. -/
theorem balance {m : ℝ} (hm : 0 < m) {a b s : ℝ} {c : ℂ} {u v : Space}
    (he : ∀ p, ⟪ket p,u⟫_ℂ = (energy m p:ℂ) * ⟪ket p,v⟫_ℂ + 6 * profile m a b s c p) :
    ∃ χ : Space, Represents (profile m a (b+1) s c) χ := by
  obtain ⟨χ,hχ⟩ := divide hm u
  refine ⟨χ-v,fun p => ?_⟩
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (energy_pos hm p).ne')
  rw [inner_sub_right,mul_sub,hχ,he,add_sub_cancel_left,mul_left_comm,profile_step hm]

#print axioms ket_bose
#print axioms component_summable
#print axioms divide
#print axioms profile_step
#print axioms balance
end ADM.Quantum.HalfFock.ColouredCubic
