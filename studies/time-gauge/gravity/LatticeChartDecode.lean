import LatticeChartAngles

/-! # Analytic sine coordinates on an open box of arbitrary active data -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
variable {S : Finset Site} {s t : ℝ} {d : Input S}

def arc (t : ℝ) (x : Coord S) : Coord S := fun i b => Real.arcsin (x i b / t)
def bind (s t : ℝ) (d : Input S) : Input S :=
  (Real.arcsin ((Real.exp (-d.1)-Real.exp (-s))/t), arc t d.2.1, arc t d.2.2)

structure Inside (s t : ℝ) (d : Input S) : Prop where
  radius : 0 < t
  scale : |Real.exp (-d.1)-Real.exp (-s)| < t
  x : ∀ i b, |d.2.1 i b| < t
  p : ∀ i b, |d.2.2 i b| < t

theorem inside_nhds (s : ℝ) (S : Finset Site) (ht : 0 < t) :
    ∀ᶠ d : Input S in 𝓝 (s,0,0), Inside s t d := by
  have e : Continuous (fun d : Input S => |Real.exp (-d.1)-Real.exp (-s)|) := by fun_prop
  have h (l : Input S →L[ℝ] Coord S) (hl : l (s,0,0) = 0) :
      ∀ᶠ d : Input S in 𝓝 (s,0,0), ∀ i b, |l d i b| < t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    have hb : Continuous (fun d => |l d i b|) := by fun_prop
    exact hb.continuousAt.eventually (gt_mem_nhds (by simp [hl,ht]))
  filter_upwards [e.continuousAt.eventually (gt_mem_nhds (show |Real.exp (-s)-Real.exp (-s)| < t by simp [ht])),
    h (xAngle S) rfl,h (pAngle S) rfl] with y hy hx hp
  exact ⟨ht,hy,hx,hp⟩

theorem arc_lt {u : ℝ} (ht : 0 < t) (hu : |u| < t) : |u/t| < 1 := by
  rw [abs_div,abs_of_pos ht,div_lt_one ht]
  exact hu

theorem arc_right {u : ℝ} (ht : 0 < t) (hu : |u| < t) :
    t * Real.sin (Real.arcsin (u/t)) = u := by
  obtain ⟨e,g⟩ := abs_lt.mp (arc_lt ht hu)
  rw [Real.sin_arcsin e.le g.le,mul_div_cancel₀ _ ht.ne']

theorem analytic_arc {u : ℝ} (ht : 0 < t) (hu : |u| < t) :
    ContDiffAt ℝ ω Real.arcsin (u/t) := by
  obtain ⟨a,b⟩ := abs_lt.mp (arc_lt ht hu)
  have hp : 0 < Real.cos (Real.arcsin (u/t)) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith [a,b])
  exact Real.sinPartialHomeomorph.contDiffAt_symm_deriv hp.ne' ⟨a,b⟩
    (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt

theorem Inside.analytic (h : Inside s t d) : ContDiffAt ℝ ω (bind s t) d := by
  have e (l : Input S →L[ℝ] Coord S) (hl : ∀ i b, |l d i b| < t) :
      ContDiffAt ℝ ω (fun y => arc t (l y)) d :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b =>
      (analytic_arc h.radius (hl i b)).comp d
        (((channel i b).comp l).contDiff.contDiffAt.div_const t)
  exact ((analytic_arc h.radius h.scale).comp d
    ((contDiffAt_fst.neg.exp.sub contDiffAt_const).div_const t)).prodMk
    ((e (xAngle S) h.x).prodMk (e (pAngle S) h.p))

def perturb (S : Finset Site) : Mat (Input S) := fun d => field (signal d.2.1)
def tangentData (S : Finset Site) : Mat (Input S) := fun d => field (signal d.2.2)

theorem Inside.redshift (h : Inside s t d) :
    LatticeChart.redshift (Real.exp (-s)) (lengthAngle S) t (bind s t d) = Real.exp (-d.1) := by
  change Real.exp (-s) + t * Real.sin (Real.arcsin ((Real.exp (-d.1)-Real.exp (-s))/t)) = _
  rw [arc_right h.radius h.scale,add_sub_cancel]

theorem Inside.amount (h : Inside s t d) (c : ℝ) :
    LatticeChart.amount (Real.exp (-s)) c (lengthAngle S) t (bind s t d) =
      (2/c)*Real.exp (-d.1) := by rw [LatticeChart.amount,h.redshift]

theorem Inside.perturb (h : Inside s t d) :
    t • LatticeChart.perturb S (bind s t d) = field d.2.1 := by
  rw [LatticeChart.perturb,← field_scale]
  congr 1
  exact funext fun i => funext fun b => arc_right h.radius (h.x i b)

theorem Inside.prepare (h : Inside s t d) :
    LatticeChart.prepare (Real.exp (-s)) (lengthAngle S) (tangentData S) t (bind s t d) =
      Real.exp (-(2*d.1)) • field d.2.2 := by
  rw [LatticeChart.prepare,h.redshift,sq,← Real.exp_add,show -d.1 + -d.1 = -(2*d.1) by ring]
  change _ • t • field _ = _
  rw [← field_scale]
  congr 2
  exact funext fun i => funext fun b => arc_right h.radius (h.p i b)

#print axioms Inside.analytic
#print axioms Inside.perturb
#print axioms Inside.prepare
end ADM.Quantum.LatticeChart
