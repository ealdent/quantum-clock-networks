import GowdyVolumeTightFamily

/-! # Bounded changes in integrated subtraction preserve localization

Two admissible scalar subtractions of the same model can have large
individual actions. Only their integrated difference enters the
relative unitary. The position threshold statement needs a bound on
that difference at the one log area under consideration. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

open VolumeSubtract (Cut)
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {t : ι → ℝ} {M d ε : ℝ}

theorem relative (d e : ∀ i, Cut (A i)) (a : ℝ) (X : ∀ i, Kin (E i)) :
    (fun i => (history (e i).model).U 0 a (X i)) =
      fun i => run ((d i).action 0 a - (e i).action 0 a)
        ((history (d i).model).U 0 a (X i)) := by
  funext i
  rw [Cut.history_eq,Cut.history_eq,← VolumeSubtract.run_add,
    show (d i).action 0 a - (e i).action 0 a + -(d i).action 0 a =
      -(e i).action 0 a by ring]

theorem cut_lower (d e : ∀ i, Cut (A i)) (a : ℝ) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (hp : Localized u (fun i => (d i).model) X a)
    (ht : ∀ᶠ i in u, -M ≤ (d i).action 0 a - (e i).action 0 a) :
    LowerTight u (fun i => (e i).model) X a := by
  rw [lower_iff,relative d e]
  rw [localized_iff] at hp
  exact hp.run_lower (by simpa only [LinearIsometryEquiv.norm_map] using hn) ht

theorem cut_upper (d e : ∀ i, Cut (A i)) (a : ℝ) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (hp : Localized u (fun i => (d i).model) X a)
    (ht : ∀ᶠ i in u, (d i).action 0 a - (e i).action 0 a ≤ M) :
    UpperTight u (fun i => (e i).model) X a := by
  rw [upper_iff,relative d e]
  rw [localized_iff] at hp
  exact hp.run_upper (by simpa only [LinearIsometryEquiv.norm_map] using hn) ht

theorem cut_iff (d e : ∀ i, Cut (A i)) (a : ℝ) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (ht : ∀ᶠ i in u, |(d i).action 0 a - (e i).action 0 a| ≤ M) :
    Localized u (fun i => (e i).model) X a ↔ Localized u (fun i => (d i).model) X a := by
  rw [localized_iff,localized_iff,relative d e]
  exact run_iff (by simpa only [LinearIsometryEquiv.norm_map] using hn) ht

theorem model_iff (d : ∀ i, Cut (A i)) (a : ℝ) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (ht : ∀ᶠ i in u, |(d i).action 0 a| ≤ M) :
    Localized u (fun i => (d i).model) X a ↔ Localized u A X a := by
  rw [localized_iff,localized_iff]
  have he : (fun i => (history (d i).model).U 0 a (X i)) =
      fun i => run (-(d i).action 0 a) ((history (A i)).U 0 a (X i)) :=
    funext (fun i => (d i).history_eq 0 a (X i))
  rw [he]
  apply run_iff (M := M)
  · simpa only [LinearIsometryEquiv.norm_map] using hn
  · simpa only [abs_neg] using ht

#print axioms relative
#print axioms cut_lower
#print axioms cut_upper
#print axioms cut_iff
#print axioms model_iff

end ADM.Gowdy.VolumeTight
