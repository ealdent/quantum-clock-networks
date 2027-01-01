import TorusOsgoodWindow

/-! # Joint semiclassical and sharp phase-space localization limit in operator norm -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


variable {F G U : ℝ → Detector} {α : ℝ → ℝ} {ι : Type} {L : Filter ι}
  {b₀ : ι → ScaleTT.Frame} {X : ι → Detector} {ε : ι → ℝ}

def pull (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (U : Detector) : End :=
  let W := (clockU frame ρ w t).toContinuousLinearEquiv
  W.symm.toContinuousLinearMap.comp (((U.dilate frame.unit).act).comp W.toContinuousLinearMap)

theorem Windowing.contraction (q : Windowing L b₀ (F 0) X ε) :
    ∀ᶠ j in L, ∀ x : ↥neutral, ‖x‖ ≤ 1 → ‖(X j).act x‖ ≤ 1 :=
  q.bound.mono fun j hj x hx => (X j).toProbe.acts_contraction hj (x:=x.val) hx

abbrev UnitBall := {x : ↥neutral // ‖x‖ ≤ 1}

theorem uniform_ball {A : ι → ℝ → End} (h : UniformZero (L ×ˢ (⊤ : Filter UnitBall)) T
    (fun j t => ‖A j.1 t j.2.val‖)) : UniformZero L T (fun j t => ‖A j t‖) := by
  intro d hd
  have hf : ∀ᶠ j in L, ∀ x : UnitBall, ∀ t, |t| ≤ T → |‖A j t x.val‖| < d/2 :=
    mem_prod_top.mp (h (d/2) (half_pos hd))
  filter_upwards [hf] with j hj t ht
  rw [abs_of_nonneg (norm_nonneg (A j t))]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hd).le ?_) (half_lt_self hd)
  intro x hx
  exact (le_abs_self _).trans (hj ⟨x,hx.le⟩ t ht).le

theorem pull_error (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (U A : Detector) (r : ℝ) (x : ↥neutral) :
    ((pull frame ρ w t U - (r:ℂ) • (1:End)) * A.act) x =
      (clockU frame ρ w t).symm ((U.dilate frame.unit).act (clockU frame ρ w t (A.act x))) -
        (r:ℂ) • A.act x := rfl

/-- The physical localization window may shrink arbitrarily with Planck's
constant. Its selection symbol need only be bounded measurable and invariant. -/
theorem Comparison.localized (p : Comparison T D C β ρ w F G) (r : Reading T F U α)
    (ht : 0 ≤ T) (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (q : Windowing L b₀ (F 0) X ε) :
    UniformZero L T (fun j t =>
      ‖(pull (b₀ j) ρ w t (U t) - (α t:ℂ) • (1:End)) * (X j).act‖) := by
  let Y := UnitBall
  let J : Filter (ι × Y) := L ×ˢ ⊤
  have hp : Tendsto (Prod.fst : ι × Y → ι) J L := tendsto_fst
  have hq : Windowing J (b₀ ∘ Prod.fst) (F 0) (X ∘ Prod.fst) (ε ∘ Prod.fst) :=
    ⟨hp.eventually q.bound,hp.eventually q.select,q.shrink.comp hp⟩
  have hi := p.image_energy (b₀:=b₀ ∘ Prod.fst) (L:=J) ht (hh.comp hp) hq
    (x:=fun i => i.2.val) (Eventually.of_forall fun i => i.2.property)
  have he := p.readout (L:=J) (v:=fun j => (X j.1).act j.2.val) (b₀:=b₀ ∘ Prod.fst) r (fun j => hb j.1) (hh.comp hp)
    ((hp.eventually q.contraction).mono fun j hj => hj j.2.val j.2.property) hi
  apply uniform_ball
  simp only [pull_error]
  exact he

#print axioms Comparison.localized
end ADM.Quantum.Osgood
