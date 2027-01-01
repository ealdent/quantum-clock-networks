import SliceAdmissibleTorusClass
import SliceContinuousEinsteinDirection

/-! # A marked Einstein band detected by globally embedded probes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Pair Endpoint.TwoSite Torus EinsteinBand
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
variable {s c a h : ℝ} {u : Atlas s c} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Readout (Label a) E} {U' : Set Surface}

theorem band_sharp (w : Window u a) (b : Gauge u) (hA : horizontal 0 ∈ U') :
    Sharp U' (frames w b) D ↔ D.sharp = ⊤ := by
  refine ⟨fun hs => top_unique (fun f _ => hs f fun ξ η he => congrArg f ?_),
    fun hs f _ => by rw [hs]; trivial⟩
  have hg : (frames w b ξ).g base.1 = (frames w b η).g base.1 :=
    (Prod.mk.inj (he _ hA)).1
  have hl := row_zero w b ξ (fun _ => 1)
  rw [hg,row_zero, direction_apply,one_mul,one_mul] at hl
  apply Subtype.ext
  exact mul_right_cancel₀ (by positivity : Real.sqrt 2/2 ≠ 0)
    (add_left_cancel (mul_left_cancel₀ (Real.exp_pos _).ne' hl.symm))

theorem Torus.U.band_separating (w : Window u a) (b : Gauge u) (hh : h ≠ 0)
    (hp : Paired (U (frames w b) spatial) (frames w b) D h)
    (r : Marks (U (frames w b) spatial) (frames w b) D h) :
    r.Exact ↔ D.sharp = ⊤ :=
  (U.classify (family w b) (band_periodic w b) ⟨0,le_rfl,(half_pos w.pos).le⟩ hh hp r).trans
    (band_sharp w b (Torus.band_horizontal w b (by simpa using w.pos)))

theorem Torus.EU.band_separating (w : Window u a) (b : Gauge u) (hh : h ≠ 0)
    (hp : Paired (EU (frames w b) spatial) (frames w b) D h)
    (r : Marks (EU (frames w b) spatial) (frames w b) D h) :
    r.Exact ↔ D.sharp = ⊤ :=
  (EU.classify (family w b) (band_periodic w b) ⟨0,le_rfl,(half_pos w.pos).le⟩ hh hp r).trans
    (band_sharp w b (EU.band_horizontal w b (by simpa using w.pos)))
#print axioms band_sharp
#print axioms Torus.U.band_separating
#print axioms Torus.EU.band_separating

end LocalAction

end ADM.Slice
