import Formal.ClockLampPathBoundary

/-!
Use an index-dependent offset from each bound. Every pair of
thresholds has room for two prescribed margins. This also
covers empty bins with repeated cumulative values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

variable (R : Rule levels a A) (g : A → Fin (n+1))

def Spaced (θ : Fin n → ℝ) (d : ℝ) := ∀ i j, i < j → θ i + 2*d < θ j

theorem room_nn (n : ℕ) (m : 0 ≤ d) : 0 ≤ room n d := by unfold room; positivity

theorem place (h : Separated R g (z-room n d) (room n d)) (p : 0 ≤ d) :
    ∃ θ : Fin n → ℝ, Spaced θ d ∧ (∀ j, Margin R (θ j) z d) ∧ Crosses R.time g θ := by
  obtain ⟨t,b,l,u,v⟩ := bounds R g h
  let w (i : Fin n) := ((n:ℝ)-i.val)*(2*d+1)
  let θ := fun i => t i - d - w i
  have j (i : Fin n) : 0 < w i :=
    mul_pos (sub_pos.mpr (by exact_mod_cast i.isLt)) (by positivity)
  have f (i : A) (k : Fin n) (r : g i < k.succ) : R.time i+d < θ k := by
    have a := u i k r
    unfold room at a
    unfold θ w
    linarith only [a,show 0 ≤ (k.val:ℝ)*(2*d+1) by positivity]
  have e (i : A) (k : Fin n) (r : k.succ ≤ g i) : θ k+d < R.time i := by
    unfold θ
    linarith only [j k,v i k r]
  refine ⟨θ,?_,fun k => ⟨?_,fun i => ⟨?_,?_⟩⟩,?_⟩
  · intro i k r
    have a : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast r
    unfold θ w
    linarith only [b r.le,mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2*d+1)]
  · unfold θ
    linarith only [l k,j k]
  · exact (h.1 i).trans_le (sub_le_self _ (room_nn n p))
  · exact (lt_or_ge (g i) k.succ).imp (f i k) (e i k)
  intro i k
  exact ⟨fun r => by linarith [f i k r],fun r => lt_of_not_ge fun t => by linarith [e i k t]⟩

end ClockNetwork.LampPath
