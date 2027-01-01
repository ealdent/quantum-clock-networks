import TorusSharpFluctuation

/-! # Persistence of arbitrarily large shear fluctuations -/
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

variable {d κ C M : ℝ} {L : Op D} {A : Path ↥neutral}
  {B : ℝ → ↥neutral →L[ℂ] ↥neutral}

/-- A lower bound valid against all scalar readings, even the state's own mean. -/
def Large (L : Op D) (d M : ℝ) (x : ↥neutral) :=
  ∃ y, Scaled L d x y ∧ ∀ c : ℂ, M < ‖y - c • x‖

theorem Evolves.large (law : Evolves A κ L d B) (hC : 0 ≤ C)
    (hc : ∀ r, ‖B r‖ ≤ C) (hx : ‖x‖ = 1) (ht : |t| ≤ T)
    (hy : Large L d (M + T*C) x) : Large L d M (A.U κ 0 t x) := by
  obtain ⟨y,hm,hy⟩ := hy
  obtain ⟨Y,_,hY⟩ := law.advance 0 hm
  refine ⟨Y t,(hY t).1,fun c => ?_⟩
  have he := (abs_le.mp (law.fluctuation hm (hY t).1 (fun r _ => hc r) c)).1
  rw [sub_zero,hx,mul_one] at he
  linarith only [he,hy c,mul_le_mul_of_nonneg_right ht hC]

def Unresolved (T : ℝ) (ρ : TorusQuantum.Width) (R : ℝ → ℝ)
    (X : ℝ → ℝ → ↥neutral) :=
  ∀ h > 0, ∀ t, |t| ≤ T → ∀ i,
    Large (Q i) (positionScale ρ h) (R h) (X h t) ∧
    Large (P h i) (positionScale ρ h)⁻¹ (R h) (X h t)

theorem no_tracking {R : ℝ → ℝ} {X : ℝ → ℝ → ↥neutral} {γ : ℝ → Input}
    (hT : 0 ≤ T) (hr : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 ≤ R h)
    (h : Unresolved T ρ R X) : ¬ SharpTracks T γ ρ X := by
  intro hs
  obtain ⟨Y,hy,he⟩ := (hs 0).1
  obtain ⟨m,hm,hr',he'⟩ := ((show ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < m from self_mem_nhdsWithin).and (hr.and (he 1 zero_lt_one))).exists
  have ht : |(0:ℝ)| ≤ T := by simpa only [abs_zero] using hT
  change 0 < m at hm
  obtain ⟨y,hg,hb⟩ := (h m hm 0 ht 0).1
  rw [Scaled.unique (Q_sym 0) (scale_pos ρ hm).ne' hg (hy m hm 0)] at hb
  exact ((hr'.trans_lt (hb _)).asymm (lt_of_abs_lt (he' 0 ht)))

#print axioms Evolves.large
#print axioms no_tracking

end ADM.Quantum.Sharp.Free
