import ExpandingFourthRate

/-! # Optimal common finite-power approximation rate under any finite list of local tilts -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value
open Antisym

/-- Each entry acts on all lapse profiles with the same local label and coefficient. -/
def stack (H : R → Op) : List (ℂ × L) → R → Op
  | [] => H
  | (k,a) :: ps => Antisym.dress k a (stack H ps)

theorem stack_calibrated {H : R → Op} (h : Antisym.Admissible H) (ps : List (ℂ × L)) :
    Antisym.Admissible (stack H ps) ∧
    ∀ r s f n g, calibrated (stack H ps) r s f n g = calibrated H r s f n g := by
  induction ps with
  | nil => exact ⟨h,fun _ _ _ _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨k,a⟩ := p
    exact ⟨ih.1.dressed k a,fun r s f n g =>
      (ih.1.calibration k a r s f n g).trans (ih.2 r s f n g)⟩

theorem tilts_calibrate (u : Interaction) (Λ : ℝ) (P : ℝ → List (ℂ × L)) :
    Calibrates (fun t => stack (scaled t u Λ) (P t)) := by
  intro t s f g
  rw [(stack_calibrated (scaled_admissible t u Λ) (P t)).2,calibrated_eq,one_mul]

/-- No prior bound or regularity on the number, size or local labels of the tilts
as functions of scale. The limiting operators are arbitrary. -/
def attainable (u : Interaction) (Λ : ℝ) : Set ℝ :=
  {δ | ∃ (P : ℝ → List (ℂ × L)) (B : R → Op),
    ∀ r, Tracks δ (fun t => stack (scaled t u Λ) (P t) r) (B r)}

theorem attainable_le {u : Interaction} {Λ δ : ℝ} (h : δ ∈ attainable u Λ) :
    δ ≤ 4/3 := by
  obtain ⟨P,B,hB⟩ := h
  exact (tilts_calibrate u Λ P).bound hB

def corrections (c a t : ℝ) : List (ℂ × L) :=
  [(waveNumber (a^3) (-2/3*t),density), (waveNumber a (2/3*t),A₀),
    (waveNumber c (2*t),metric.v)]

theorem normal4_stack (t c a : ℝ) (u : Interaction) (Λ : ℝ) :
    normal4 t c a u Λ = stack (scaled t u Λ) (corrections c a t) := rfl

theorem even_optimal {u : Interaction} {κ d Λ c a : ℝ}
    (h : Model u κ 0 d) (hc : Branch Λ c) (ha : a*c = -4) :
    IsGreatest (attainable u Λ) (4/3) := by
  refine ⟨⟨corrections c a,carrier κ c,?_⟩,fun _ hd => attainable_le hd⟩
  intro r
  exact even_tracks h hc ha r

theorem even_words {u : Interaction} {κ d Λ c a m : ℝ}
    (h : Model u κ 0 d) (hc : Branch Λ c) (ha : a*c = -4)
    (hm : κ = m^2 + rateH c^2) (P : Expression) :
    Tracks (4/3) (fun t => P.run (damped4 t c a m u Λ)) (P.run (limitNormal c m)) :=
  Expression.tracks (by norm_num) (even_damped_tracks h hc ha hm) P

#print axioms stack_calibrated
#print axioms attainable_le
#print axioms even_optimal
#print axioms even_words

end ADM.Quantum.Response.Fourth
