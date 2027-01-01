import TorusModuliField

/-! # A common analytic parameter box for the finite waves and all five moduli -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeChart (Mat Window Regular base amount prepare linked system joint_box
  arc_right analytic_arc Complement scalarEq vectorEq)

variable {S : Finset Site} {s t c : ℝ} {d : Input S}

/-- Only the constant entries require new bounds. -/
structure Inside (s t : ℝ) (d : Input S) : Prop where
  old : LatticeChart.Inside s t (waves S d)
  x : ∀ i, |d.2.1.1 i| < t
  p : ∀ i, |d.2.2.1 i| < t

theorem Inside.radius (h : Inside s t d) : 0 < t := h.old.radius

theorem Inside.scale (h : Inside s t d) : |Real.exp (-d.1) - Real.exp (-s)| < t := h.old.scale

theorem Inside.nhds (h : Inside s t d) : ∀ᶠ y in 𝓝 d, Inside s t y := by
  have bound (l : Input S →L[ℝ] Coord S) (hl : ∀ i, |(l d).1 i| < t) :
      ∀ᶠ y in 𝓝 d, ∀ i, |(l y).1 i| < t := by
    refine eventually_all.mpr fun i => ?_
    have he : Continuous (fun y => |(l y).1 i|) := by fun_prop
    exact he.continuousAt.eventually (gt_mem_nhds (hl i))
  filter_upwards [((waves S).continuous.tendsto d).eventually h.old.nhds,
    bound (xAngle S) h.x,bound (pAngle S) h.p] with y hy hx hp
  exact ⟨hy,hx,hp⟩

theorem inside_nhds (s : ℝ) (S : Finset Site) (ht : 0 < t) :
    ∀ᶠ d : Input S in 𝓝 (s,0,0), Inside s t d :=
  Inside.nhds ⟨(LatticeChart.inside_nhds s S ht).self_of_nhds,
    fun _ => show |(0:ℝ)| < t by simpa,fun _ => show |(0:ℝ)| < t by simpa⟩

def arc (t : ℝ) (x : Coord S) : Coord S :=
  (fun i => Real.arcsin (x.1 i / t), LatticeChart.arc t x.2)

def bind (s t : ℝ) (d : Input S) : Input S :=
  ((LatticeChart.bind s t (waves S d)).1,arc t d.2.1,arc t d.2.2)

theorem Inside.analytic (h : Inside s t d) : ContDiffAt ℝ ω (bind s t) d := by
  have e (l : Input S →L[ℝ] Coord S) (hl : ∀ i, |(l d).1 i| < t) :
      ContDiffAt ℝ ω (fun y i => Real.arcsin ((l y).1 i / t)) d := by
    refine contDiffAt_pi.mpr fun i => ?_
    let k := (ContinuousLinearMap.proj i : Hom →L[ℝ] ℝ).comp ((homAngle S).comp l)
    have a := (analytic_arc h.radius (hl i)).comp d (k.contDiff.contDiffAt.div_const t)
    exact a
  have a := h.old.analytic.comp d (waves S).contDiff.contDiffAt
  exact a.fst.prodMk (((e (xAngle S) h.x).prodMk a.snd.fst).prodMk
    ((e (pAngle S) h.p).prodMk a.snd.snd))

private theorem decode_field (x : Coord S) (ht : 0 < t) (hh : ∀ i, |x.1 i| < t)
    (hw : ∀ i b, |x.2 i b| < t) : t • field (signal (arc t x)) = field x := by
  rw [← field_scale]
  exact congrArg field (Prod.ext (funext fun i => arc_right ht (hh i))
    (funext fun i => funext fun b => arc_right ht (hw i b)))

def perturb (S : Finset Site) : Mat (Input S) := fun d => field (signal d.2.1)
def tangentData (S : Finset Site) : Mat (Input S) := fun d => field (signal d.2.2)

def boxZ (S : Finset Site) (t : ℝ) := base (perturb S) t
def boxD (S : Finset Site) (s c t : ℝ) := amount (Real.exp (-s)) c (lengthAngle S) t
def boxP (S : Finset Site) (s t : ℝ) := prepare (Real.exp (-s)) (lengthAngle S) (tangentData S) t

theorem Inside.perturb (h : Inside s t d) :
    t • TorusModuli.perturb S (bind s t d) = field d.2.1 :=
  decode_field d.2.1 h.radius h.x h.old.x

theorem Inside.amount (h : Inside s t d) (c : ℝ) :
    boxD S s c t (bind s t d) = (2/c)*Real.exp (-d.1) := h.old.amount c

theorem Inside.prepare (h : Inside s t d) :
    boxP S s t (bind s t d) = Real.exp (-(2*d.1)) • field d.2.2 := by
  have e : LatticeChart.redshift (Real.exp (-s)) (lengthAngle S) t (bind s t d) =
      Real.exp (-d.1) := h.old.redshift
  rw [boxP,LatticeChart.prepare,e,sq,← Real.exp_add,show -d.1 + -d.1 = -(2*d.1) by ring]
  exact congrArg (_ • ·) (decode_field d.2.2 h.radius h.p h.old.p)

/-- A single joint Fourier record, before choosing a point in the open box. -/
structure Chart (S : Finset Site) (s c : ℝ) where
  t : ℝ
  M : ℝ
  D : ℝ
  Y : Mat (Input S)
  branch : c ≠ 0
  radius : 0 < t
  bounds : Window (boxZ S t) (boxD S s c t) (boxP S s t) (t • perturb S) M D
  regular : Regular (linked (boxZ S t) (boxD S s c t) (boxP S s t)) Y (2*M)
  solves : system (boxZ S t) (boxD S s c t) (boxP S s t) Y = 0

theorem chart_exists (S : Finset Site) (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Nonempty (Chart S s c) := by
  obtain ⟨t,M,D,Y,ht,hw,hr,he⟩ :=
    joint_box (angular_shape (xAngle S)) (angular_shape (pAngle S))
      (Real.exp (-s)) c (lengthAngle S)
  exact ⟨⟨t,M,D,Y,hc,ht,hw,hr,he⟩⟩

variable (u : Chart S s c)

def Chart.core (d : Input S) := boxZ S u.t (bind s u.t d)
def Chart.Z (d : Input S) := u.Y (bind s u.t d)
def Chart.P (d : Input S) := Real.exp (-(2*d.1)) • field d.2.2 + u.Z d
def Chart.z (d : Input S) := HJ.rescale (2*d.1) (u.core d)
def Chart.q (d : Input S) := (g (u.z d)).q
def Chart.H (d : Input S) := c/2 * (coordPair d.2.2 d.2.1 + Real.exp (2*d.1) * avg (diag (u.Z d)))

theorem Chart.near : ∀ᶠ d : Input S in 𝓝 (s,0,0), Inside s u.t d :=
  inside_nhds s S u.radius

theorem Chart.complement (d : Input S) : Complement (u.Z d) := u.regular.aligned.comp _

theorem Chart.sym (d : Input S) : Sym (u.P d) :=
  sym_plus (sym_scale (field_trig d.2.2).sym _) (u.complement d).sym

def Chart.W (d : Input S) := initial (u.z d) c (u.P d) (u.sym d)

theorem Chart.phi (d : Input S) : Quantum.phi (u.core d) = 0 :=
  LatticeExact.path_scalar_zero (field_trig (signal (bind s u.t d).2.1)).sym u.t

theorem Chart.metric (h : Inside s u.t d) : (g (u.core d)).q = delta + field d.2.1 := by
  rw [Chart.core,u.bounds.metric,Pi.smul_apply,h.perturb]

theorem Chart.physical_metric (h : Inside s u.t d) :
    u.q d = Real.exp (2*d.1) • (delta + field d.2.1) :=
  congrArg (Real.exp (2*d.1) • ·) (u.metric h)

theorem Chart.scalar (h : Inside s u.t d) :
    scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) (u.P d) = 0 := by
  have e := congrFun (congrArg Prod.fst u.solves) (bind s u.t d)
  simpa only [system,Prod.fst_zero,Pi.zero_apply,h.amount,h.prepare] using e

theorem Chart.vector (h : Inside s u.t d) (j : I) :
    vectorEq (u.core d) (u.P d) j = 0 := by
  have e := congrFun (congrFun (congrArg Prod.snd u.solves) j) (bind s u.t d)
  change vectorEq (u.core d) (boxP S s u.t (bind s u.t d) + u.Z d) j = 0 at e
  rwa [h.prepare] at e

#print axioms Inside.analytic
#print axioms chart_exists
#print axioms Chart.physical_metric
#print axioms Chart.scalar
#print axioms Chart.vector
end ADM.Quantum.TorusModuli
