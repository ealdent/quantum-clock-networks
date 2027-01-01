import TorusSharpEscapeDevices

/-! # Stability across a prescribed finite range of settings -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

variable {X Y : State} {f : ℝ → ℝ} {m b' : ℝ → ℕ} {S : Decoder}

/-- All settings from the baseline resolution up to an arbitrary finite extra budget. -/
def Band (T : ℝ) (S : Decoder) (m b : ℝ → ℕ) (X : State) (f : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ j ≤ b h, ∀ t, |t| ≤ T →
    ‖S h hh (m h + j) (X h t) - (f t:ℂ) • X h t‖ < ε

theorem Every.band (he : Every T S m X f) (b : ℝ → ℕ) : Band T S m b X f := by
  intro δ hd
  filter_upwards [every_iff.mp he δ hd] with h hh
  exact fun hp j _ => hh hp _ (Nat.le_add_right (m h) j)

theorem Band.close (hc : ∀ t, |t| ≤ T → |f t| ≤ a/4)
    (he : Band T S m b' X f)
    (hy : ∀ h, ∀ hh : 0 < h, ∀ j ≤ b' h, ∀ t, let v := Y h t - X h t
      ‖v‖ ≤ h ∧ ‖S h hh (m h+j) v‖ ≤ h) :
    Band T S m b' Y f := by
  intro δ hd
  have hl : Tendsto (fun h => h + a/4*h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h0.add (h0.const_mul (a/4))
  filter_upwards [he _ (half_pos hd),hl.eventually (gt_mem_nhds (half_pos hd))] with h hh hl'
  intro hp j hj t ht
  obtain ⟨hv,hs⟩ := hy h hp j hj t
  let L := S h hp (m h+j)
  let r := (f t:ℂ)
  have hL : ‖L (Y h t-X h t) - r • (Y h t-X h t)‖ < δ/2 := by
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add hs (mul_le_mul (hc t ht) hv (norm_nonneg _)
      ((abs_nonneg _).trans (hc t ht)))).trans_lt hl'
  rw [map_sub,smul_sub,sub_sub_sub_comm] at hL
  have hb := norm_sub_le_norm_sub_add_norm_sub (L (Y h t) - r • Y h t)
    (L (X h t) - r • X h t) 0
  simp only [sub_zero] at hb
  exact hb.trans_lt ((add_lt_add hL (hh hp j hj t ht)).trans_eq (add_halves _))

#print axioms Every.band
#print axioms Band.close

end ADM.Quantum.Sharp.Free
