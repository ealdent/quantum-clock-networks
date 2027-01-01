import TorusSignalFixed

/-! # Excluding uncoupled energies even after compression to four neutral occupations -/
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

/-- On the four slots, a sum of a shear-only and a wave-only energy would
    have these entries. Arbitrary complex entries and offsets are allowed. -/
def LocalSum (g : Fin 5) (j : Site) (B : Action) : Prop :=
  ∃ L R : Bool → Bool → ℂ, ∀ h p k q : Bool,
    ⟪state g j h p,B (state g j k q)⟫_ℂ =
      (if p = q then L h k else 0) + (if h = k then R p q else 0)

theorem LocalSum.zero {g : Fin 5} {j : Site} {B : Action} (hB : LocalSum g j B) :
    read g j B = 0 := by
  obtain ⟨L,R,h⟩ := hB
  simp only [read,score,h,↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,
    add_zero,Complex.zero_re,sub_self]

theorem read_distance (g : Fin 5) (A B : Action) (hB : LocalSum g j B) :
    |read g j A| / 4 ≤ ‖A-B‖ := by
  have he : read g j (A-B) = read g j A := by
    calc
      _ = read g j A - read g j B := by
        simp only [read,score,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
        ring
      _ = _ := by rw [hB.zero,sub_zero]
  rw [← he]
  obtain ⟨p,q,h⟩ := read_entry j g (A-B)
  refine h.trans ((norm_inner_le_norm _ _).trans ?_)
  rw [state_unit,one_mul]
  simpa only [state_unit,mul_one] using (A-B).le_opNorm (state g j false q)

/-- The *same* four-slot compression rules out every uncoupled comparison,
    at a fixed fraction of the classical coefficient, for all small m. -/
theorem interaction :
    ∃ g : Fin 5, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ B : Action, LocalSum g j B →
      reserve b ρ s j * m^3 < ‖energy (dial b m) ρ ha s - B‖ := by
  obtain ⟨g,hg⟩ := large b ρ j u
  refine ⟨g,?_⟩
  filter_upwards [self_mem_nhdsWithin,(read_limit b ρ ha j g).abs.eventually
    (lt_mem_nhds hg)] with m hm he
  intro B hB
  refine lt_of_lt_of_le ?_ (read_distance j g _ B hB)
  change 0 < m at hm
  change amplitude b ρ s j / 6 < |read g j (energy (dial b m) ρ ha s)/m^3| at he
  rw [abs_div,abs_of_pos (pow_pos hm _),lt_div_iff₀ (pow_pos hm _)] at he
  unfold reserve
  linarith

#print axioms interaction
end ADM.Quantum.AntiWick.Infinite.Signal
