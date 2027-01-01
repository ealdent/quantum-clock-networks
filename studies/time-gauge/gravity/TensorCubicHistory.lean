import TensorCubicPull

/-! # Compare different unknown starts by extending the silent part of an experiment -/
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

namespace Readout
open Binary
open scoped ComplexConjugate

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

structure History (s t : ℝ) (f : ℝ → ℂ) : Prop extends Bump s t f where
  before : ∀ r ≤ s, f r = 0
  after : ∀ r ≥ t, f r = 0
  duration : s < t

theorem History.pad (h : History s t f) (hv : v ≤ s) : Bump v t f := by
  rcases hv.eq_or_lt with he|he
  · subst v
    exact h.toBump
  refine ⟨h.regular,?_,h.right⟩
  filter_upwards [gt_mem_nhds he] with r hr
  exact h.before r (le_of_lt hr)

theorem History.same (h : History s t f) (hv : v ≤ s)
    (hc : c ≠ 0) (e : Catalog) (g : Triad) :
    transition v t c f g = transition s t c f g := by
  rw [← integrated_source (h.pad hv) hc _ e,← integrated_source h.toBump hc _ e]
  have z : (∫ r in v..s, f r * sourceRate g e c r) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=v) (b:=s) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hv] at hr
    dsimp only
    rw [h.before r hr.2,zero_mul]
  have hF := h.regular.continuous.mul (rate_continuous e g hc)
  exact (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable v s)
    (hF.intervalIntegrable s t)).symm.trans (by rw [z,zero_add])

namespace Map
variable (L : Map c d)

def inverse (r : ℝ) := (r-L.b)/L.a

theorem right_inv (r : ℝ) : L.atTime (L.inverse r) = r := by
  rw [atTime,inverse,mul_div_cancel₀ _ L.positive.ne',sub_add_cancel]

theorem match_iff (h : History s t f) (k : History u (L.atTime t) p)
    (hc : c ≠ 0) (hd : d ≠ 0) (e : Catalog) :
    (∀ g : Triad, transition s t c f g = transition u (L.atTime t) d p g) ↔
    f = L.pull p := by
  let r := min s (L.inverse u)
  have hr : r ≤ s := min_le_left _ _
  have ha : L.atTime r ≤ u := (L.strict.monotone (min_le_right s (L.inverse u))).trans_eq
    (L.right_inv _)
  have hp := k.pad ha
  have eq (g : Triad) :
      transition s t c f g = transition u (L.atTime t) d p g ↔
        transition r t c f g = transition r t c (L.pull p) g := by
    rw [h.same hr hc e,L.transfer hc hd e hp,k.same ha hd e]
  constructor
  · intro hk
    have he := Scan.from_all (h.pad hr) (L.pull_bump hp) hc (hr.trans_lt h.duration) e t
      (fun g => (eq g).mp (hk g))
    funext y
    by_cases a : y ≤ r
    · rw [h.before y (a.trans hr),pull,k.before _ ((L.strict.monotone a).trans ha),zero_div]
    by_cases b : t ≤ y
    · rw [h.after y b,pull,k.after _ (L.strict.monotone b),zero_div]
    exact he ⟨(lt_of_not_ge a).le,(lt_of_not_ge b).le⟩
  · intro hf g
    exact (eq g).mpr (by rw [hf])

end Map

#print axioms History.same
#print axioms Map.match_iff

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
