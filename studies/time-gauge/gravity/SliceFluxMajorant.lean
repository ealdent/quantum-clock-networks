import SliceFluxUniformDecay
import SliceFluxCreator

/-! # One summable envelope for all small changes of graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem weight_le (m : Label) : weight m ≤ freq m.val.1^2 := by
  have h : 1 ≤ freq m.val.1 := ν_floor (m,false)
  have hp := freq_pos m.property
  apply (Real.sqrt_le_iff).mpr
  refine ⟨sq_nonneg _,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 3),pow_pos hp 3]

theorem amplitude_bound {a : Index → ℝ} {B : ℝ}
    (ha : ∀ i, ν i ^ 6 * |a i| ≤ B) (m : Label) :
    ‖phasor a m‖ ≤ 4 * B * (1 / freq m.val.1 ^ 4) := by
  have he (b : Bool) : |2 * weight m * a (m,b)| ≤ 2 * B * (1 / freq m.val.1 ^ 4) := by
    have hp := freq_pos m.property
    have hv := weight_pos m
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * weight m),← mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * freq m.val.1^2 * |a (m,b)| * freq m.val.1^4 := by
        gcongr
        exact weight_le m
      _ = 2 * (ν (m,b)^6 * |a (m,b)|) := by rw [ν]; ring
      _ ≤ _ := by gcongr; exact ha _
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (he false) (he true)).trans_eq (by ring)

theorem amplitude_majorant {F : ℝ → Data} (hf : Smooth F) (h : Spacelike T) (N : R) :
    ∃ u : Label → ℝ, Summable u ∧ ∀ᶠ s : ℝ in 𝓝 0, ∀ m : Label,
      ‖creator (T+s • N) (F s) m.val‖ ≤ u m := by
  obtain ⟨B,_,hb⟩ := hf.uniform_decay h N 3
  have hi : Function.Injective (fun m : Label => (m,false)) := fun _ _ e => congrArg Prod.fst e
  have hs : Summable (fun m : Label => 1 / freq m.val.1 ^ 4) := by
    have ht := fourth.comp_injective hi
    simpa only [Function.comp_def,ν] using ht
  refine ⟨_,hs.mul_left (4 * B),?_⟩
  filter_upwards [hb] with s he
  intro m
  rw [creator_val]
  rw [show 2 * 3 = (6:ℕ) by decide] at he
  exact amplitude_bound (a:=fun i => coefficient (T+s • N) i (F s)) he m

#print axioms weight_le
#print axioms amplitude_bound
#print axioms amplitude_majorant

end ADM.Slice.GraphFlux
