import SliceWeylLiftObserve

/-! # Continuity on number-bounded vectors with unrestricted mode support -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 340000

open Quantum.AntiWick.Infinite (neutral)

/-- Moving input, uniformly bounded in particle number, with no energy cutoff. -/
structure Controlled {Y : Type} [TopologicalSpace Y] (v : Y → Core) (N : ℕ) : Prop where
  cont : Continuous (fun y => embed (v y))
  below : ∀ y, Particles.Below N (incl (embed (v y)))

variable {Y : Type} [TopologicalSpace Y] {v : Y → Core} {N : ℕ}

theorem Controlled.fixed (Y : Type) [TopologicalSpace Y] (x : Core)
    (hn : Particles.Below N (incl (embed x))) :
    Controlled (fun _ : Y => x) N := ⟨continuous_const,fun _ => hn⟩

theorem Controlled.turn (h : Controlled v N) {ω : Y → Occ → ℝ} (hω : Continuous ω)
    {t : Y → ℝ} (ht : Continuous t) :
    Controlled (fun y => coreMove (ω y) (t y) (v y)) N where
  cont := by
    simp only [coreMove_val]
    have hi := (hω.prodMk ht).prodMk h.cont
    have hj := move_joint.comp' hi
    exact hj
  below y := move_below (ω y) (t y) (h.below y)

theorem below_diff {x y : Core} (hx : Particles.Below N (incl (embed x)))
    (hy : Particles.Below N (incl (embed y))) :
    Particles.Below N (j (vector (x-y))) := by
  intro μ hm
  change incl (embed x) μ - incl (embed y) μ = 0
  rw [hx μ hm,hy μ hm,sub_zero]

theorem Controlled.insert (h : Controlled v N) {a : Mode → ℂ}
    (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0) :
    Controlled (fun y => radiation a ha h0 (v y)) (N+1) where
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hd : Tendsto (fun u => ‖embed (v u) - embed (v y)‖) (𝓝 y) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h.cont.continuousAt
    have hb := (((hd.pow 2).const_mul (4*(N:ℝ)+2)).const_mul (∑' k, ‖a k‖^2)).sqrt
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow,mul_zero,Real.sqrt_zero] at hb
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => norm_nonneg _) fun u => ?_
    apply Real.le_sqrt_of_sq_le
    rw [← map_sub,← map_sub,← map_sub]
    exact field_norm ha (x:=vector (v u-v y)) (below_diff (h.below u) (h.below y))
  below y := Particles.field_below (x:=vector (v y)) (reindex_sum ha) (h.below y)

/-- A fixed packet, queried at a continuously selected time. -/
structure Reading (Y : Type) [TopologicalSpace Y] where
  a : Mode → ℂ
  ha : Summable (fun k => ‖a k‖^2)
  h0 : ∀ i, a (0,i) = 0
  time : Y → ℝ
  continuous : Continuous time

def Reading.act (p : Reading Y) (ω : Occ → ℝ) (y : Y) (x : Core) : Core :=
  coreMove ω (-p.time y) (radiation p.a p.ha p.h0 (coreMove ω (p.time y) x))

/-- The first listed factor is the leftmost operator. -/
def word (ps : List (Reading Y)) (ω : Occ → ℝ) (y : Y) (x : Core) : Core :=
  ps.foldr (fun p v => p.act ω y v) x

theorem word_control (ps : List (Reading Y)) (x : Core)
    (hx : Particles.Below N (incl (embed x))) :
    Controlled (fun p : (Occ → ℝ) × Y => word ps p.1 p.2 x) (N + ps.length) := by
  induction ps with
  | nil => exact Controlled.fixed _ x hx
  | cons p ps ih =>
    have hc := p.continuous.comp' (continuous_snd (X:=Occ → ℝ))
    exact ((ih.turn continuous_fst hc).insert p.ha p.h0).turn continuous_fst hc.neg

#print axioms Controlled.insert
#print axioms word_control
end ADM.Slice.Tidal.Fock.Lift
