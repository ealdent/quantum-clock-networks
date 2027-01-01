import TorusSignalDial

/-! # A quantitative off-diagonal witness on the translation-neutral Fock space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window symbol energy)
variable {s c a : ℝ} {u : Atlas s c} (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ha : Window u a) (j : Site)

theorem coefficient_ne (u : Atlas s c) :
    ∃ g, coefficient b ρ j u g ≠ 0 := by
  by_contra! h
  have e := coefficients b ρ j u
  simp only [h,mul_zero,Finset.sum_const_zero] at e
  exact (amplitude_pos b ρ s j).ne e

theorem read_entry (g : Fin 5) (A : Action) :
    ∃ p q, |read g j A| / 4 ≤ ‖⟪state g j true p,A (state g j false q)⟫_ℂ‖ := by
  by_contra! h
  have e (p q : Bool) : |score g j A p q| < |read g j A| / 4 :=
    (Complex.abs_re_le_norm _).trans_lt (h p q)
  have u := abs_lt.mp (e true true)
  have v := abs_lt.mp (e false false)
  have w := abs_lt.mp (e true false)
  have x := abs_lt.mp (e false true)
  unfold read at *
  cases le_total 0 (score g j A true true - score g j A false false -
    score g j A true false - score g j A false true) with
  | inl h => rw [abs_of_nonneg h] at u v w x; linarith
  | inr h => rw [abs_of_nonpos h] at u v w x; linarith

theorem entry :
    ∃ ε > 0, ∃ C > 0, ∃ g : Fin 5, ∀ m ∈ Ioo (0:ℝ) ε, ∃ p q : Bool,
      C*m^3 ≤ ‖⟪state g j true p,energy (dial b m) ρ ha s (state g j false q)⟫_ℂ‖ := by
  obtain ⟨g,hg⟩ := coefficient_ne b ρ j u
  have hp := abs_pos.mpr hg
  have hl := (read_limit b ρ ha j g).abs.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  refine ⟨ε,hε,|coefficient b ρ j u g|/8,by positivity,g,?_⟩
  intro m hm
  obtain ⟨p,q,hpq⟩ := read_entry j g (energy (dial b m) ρ ha s)
  refine ⟨p,q,le_trans ?_ hpq⟩
  have h : |coefficient b ρ j u g|/2 < |read g j (energy (dial b m) ρ ha s)/m^3| := he hm
  rw [abs_div,abs_of_pos (pow_pos hm.1 _),lt_div_iff₀ (pow_pos hm.1 _)] at h
  linarith

#print axioms entry
end ADM.Quantum.AntiWick.Infinite.Signal
