import SliceWeylLiftControl

/-! # Words of actual unequal-time Heisenberg operators on the encoded sector -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

namespace Reserve
variable {E : Scheme} (h : Reserve E)

/-- Restore the common phase. This is the restriction of the actual free
group on the encoded domain, including the reference energy. -/
def free (R : ℕ) (t : ℝ) : Module.End ℂ ↥(h.live R) :=
  phase (-(E.fee R*t)) • h.advance R t

theorem free_apply (R : ℕ) (t : ℝ) (x : Core) :
    h.free R t (h.identify R x) =
      phase (-(E.fee R*t)) • h.identify R (coreMove (relative E R) t x) := by
  rw [free,LinearMap.smul_apply,h.advance_apply]

theorem free_physical (R : ℕ) (t : ℝ) (x : Core) :
    (h.free R t (h.identify R x)).val.val = toAmbient (flow t (embed (h.onCore R x))) := by
  rw [free,LinearMap.smul_apply]
  change phase (-(E.fee R*t)) • (h.advance R t (h.identify R x)).val.val = _
  rw [h.advance_physical,smul_smul,← phase_add,neg_add_cancel,Particles.phase_zero,one_smul]

variable {Y : Type} [TopologicalSpace Y]

def query (R : ℕ) (p : Reading Y) (y : Y) (v : ↥(h.live R)) : ↥(h.live R) :=
  h.free R (-p.time y) (h.observe R p.a p.ha p.h0 (h.free R (p.time y) v))

def sequence (R : ℕ) (ps : List (Reading Y)) (y : Y) (v : ↥(h.live R)) : ↥(h.live R) :=
  ps.foldr (fun p w => h.query R p y w) v

theorem query_apply (R : ℕ) (p : Reading Y) (y : Y) (x : Core) :
    h.query R p y (h.identify R x) = h.identify R (p.act (relative E R) y x) := by
  rw [query,h.free_apply,map_smul,h.observe_apply,map_smul,h.free_apply,smul_smul,← phase_add,
    mul_neg,neg_neg,neg_add_cancel,Particles.phase_zero,one_smul]
  rfl

theorem sequence_apply (R : ℕ) (ps : List (Reading Y)) (y : Y) (x : Core) :
    h.sequence R ps y (h.identify R x) = h.identify R (word ps (relative E R) y x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change h.query R p y (h.sequence R ps y (h.identify R x)) = _
    rw [ih,h.query_apply]; rfl

theorem sequence_count (R : ℕ) (ps : List (Reading Y)) (y : Y)
    (x : Core) {N : ℕ} (hx : Particles.Below N (incl (embed x))) :
    Particles.Below (N + ps.length + E.extra R)
      (incl (embed (h.onCore R (word ps (relative E R) y x)))) := by
  rw [h.onCore_val,h.seat_below]
  exact (word_control ps x hx).below (relative E R,y)

include h in
/-- Strong convergence for arbitrary fixed products, uniformly over compact
sets of query schedules, in radiative coordinates. -/
theorem word_uniform (ps : List (Reading Y)) (x : Core) {K : Set Y} (hK : IsCompact K) :
    TendstoUniformlyOn (fun R y => embed (word ps (relative E R) y x))
      (fun y => embed (word ps total y x)) atTop K := by
  obtain ⟨_,hx⟩ := Particles.below (vector x)
  exact h.uniform_eval hK (fun ω y => embed (word ps ω y x)) (word_control ps x hx).cont

theorem sequence_uniform (ps : List (Reading Y)) (x : Core) {K : Set Y} (hK : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ K,
      ‖(h.sequence R ps y (h.identify R x)).val - h.physical R (embed (word ps total y x))‖ < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.word_uniform ps x hK) ε he]
    with R hr y hy
  rw [h.sequence_apply,h.identify_apply,← map_sub,LinearIsometry.norm_map]
  have hs := hr y hy
  rwa [dist_comm,dist_eq_norm] at hs

#print axioms free_physical
#print axioms query_apply
#print axioms sequence_apply
#print axioms sequence_count
#print axioms word_uniform
#print axioms sequence_uniform

end Reserve
end ADM.Slice.Tidal.Fock.Lift
