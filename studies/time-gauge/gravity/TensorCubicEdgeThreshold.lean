import TensorCubicEdgeObstruction

/-! # The exact two-ended smooth-switch criterion on all gravitational triads -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

variable {n : ℕ}

theorem Silent.next (h : Silent f r n) (he : iteratedDeriv n f r = 0) :
    Silent f r (n+1) := by
  intro m hm
  rcases (Nat.le_of_lt_succ hm).eq_or_lt with h'|h'
  · exact h' ▸ he
  exact h _ h'

theorem necessary (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (e : Catalog) (hst : s ≠ t)
    (hb : Summable (fun g => ‖data e s t c f g‖^2)) (hn : n ≤ 3) :
    Silent f s n ∧ Silent f t n := by
  induction n with
  | zero =>
    constructor <;> exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    obtain ⟨hs,ht⟩ := ih (Nat.le_of_succ_le hn)
    have ha : Summable (fun g => ‖terms e s t c f n g‖^2) := by
      simpa only [data,terms,unchanged hf hc hs ht] using hb
    refine ⟨hs.next ?_,ht.next ?_⟩
    · by_contra nz
      exact obstruct hf hc e hst hn (Or.inr ((height_ne hs hf hc 3).mpr nz)) ha
    · by_contra nz
      exact obstruct hf hc e hst hn (Or.inl ((height_ne ht hf hc 3).mpr nz)) ha

theorem silent_three : Silent f r 3 ↔ f r = 0 ∧ deriv f r = 0 ∧ deriv (deriv f) r = 0 := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),by simpa [iteratedDeriv_succ] using h 1 (by decide),
      by simpa [iteratedDeriv_succ] using h 2 (by decide)⟩
  · rintro ⟨h0,h1,h2⟩ j hj
    interval_cases j <;> simp [iteratedDeriv_succ,h0,h1,h2]

theorem iff_jets (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (e : Catalog) (hst : s ≠ t) :
    Summable (fun g => ‖data e s t c f g‖^2) ↔
      (f s = 0 ∧ deriv f s = 0 ∧ deriv (deriv f) s = 0) ∧
      (f t = 0 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0) := by
  rw [← silent_three,← silent_three]
  exact ⟨fun h => necessary hf hc e hst h le_rfl,fun h => sufficient hf hc e h.1 h.2⟩

#print axioms necessary
#print axioms silent_three
#print axioms iff_jets

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
