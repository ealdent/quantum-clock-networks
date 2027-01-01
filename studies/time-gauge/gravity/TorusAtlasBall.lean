import TorusAtlasCoordinates

/-! # The common physical domain contains both shear variables -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeChart (analytic_arc arc_right)

def wavePart : State →L[ℝ] LatticeAtlas.State :=
  height.prod ((fIn.comp xIn).prod (fIn.comp pIn))

structure Ball (s t : ℝ) (d : State) : Prop where
  old : LatticeAtlas.Ball s t (wavePart d)
  x : ∀ i, |d.2.1.1 i| < t
  p : ∀ i, |d.2.2.1 i| < t

theorem Ball.radius (h : Ball s t d) : 0 < t := h.old.radius

theorem Ball.scale (h : Ball s t d) : |Real.exp (-d.1) - Real.exp (-s)| < t := h.old.scale

theorem Ball.nhds (h : Ball s t d) : ∀ᶠ y in 𝓝 d, Ball s t y := by
  have bound (l : State →L[ℝ] Coord) (hl : ∀ i, |(l d).1 i| < t) :
      ∀ᶠ y in 𝓝 d, ∀ i, |(l y).1 i| < t := by
    refine eventually_all.mpr fun i => ?_
    have he : Continuous (fun y => |(l y).1 i|) := by fun_prop
    exact he.continuousAt.eventually (gt_mem_nhds (hl i))
  filter_upwards [(wavePart.continuous.tendsto d).eventually h.old.nhds,
    bound xIn h.x,bound pIn h.p] with y hy hx hp
  exact ⟨hy,hx,hp⟩

theorem ball_nhds (s : ℝ) (ht : 0 < t) : ∀ᶠ d : State in 𝓝 (s,0,0), Ball s t d :=
  Ball.nhds ⟨(LatticeAtlas.ball_nhds s ht).self_of_nhds,
    fun _ => show |(0:ℝ)| < t by simpa,fun _ => show |(0:ℝ)| < t by simpa⟩

theorem Ball.relaxed (h : Ball s t d) : Ball s t (weaken d) :=
  ⟨⟨h.radius,h.scale,(lighter_norm d.2.1.2).trans_lt h.old.x,
    (lighter_norm d.2.2.2).trans_lt h.old.p⟩,h.x,h.p⟩

theorem Ball.truncate (h : Ball s t d) (S : Finset Site) : Ball s t (cutoff S d) :=
  ⟨⟨h.radius,h.scale,(LatticeAtlas.trim_norm S d.2.1.2).trans_lt h.old.x,
    (LatticeAtlas.trim_norm S d.2.2.2).trans_lt h.old.p⟩,h.x,h.p⟩

def arc (t : ℝ) (x : Coord) : Coord :=
  (fun i => Real.arcsin (x.1 i / t), angles t x.2)

def param (s t : ℝ) (d : State) : State :=
  ((LatticeAtlas.param s t (wavePart d)).1,arc t d.2.1,arc t d.2.2)

theorem Ball.analytic (h : Ball s t d) : ContDiffAt ℝ ω (param s t) d := by
  have e (l : State →L[ℝ] Coord) (hl : ∀ i, |(l d).1 i| < t) :
      ContDiffAt ℝ ω (fun y i => Real.arcsin ((l y).1 i / t)) d := by
    refine contDiffAt_pi.mpr fun i => ?_
    let k := (ContinuousLinearMap.proj i : Hom →L[ℝ] ℝ).comp (hIn.comp l)
    have a := (analytic_arc h.radius (hl i)).comp d (k.contDiff.contDiffAt.div_const t)
    exact a
  have a := h.old.analytic.comp d wavePart.contDiff.contDiffAt
  exact a.fst.prodMk (((e xIn h.x).prodMk a.snd.fst).prodMk
    ((e pIn h.p).prodMk a.snd.snd))

#print axioms ball_nhds
#print axioms Ball.analytic
end ADM.Quantum.TorusAtlas
