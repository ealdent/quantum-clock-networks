import GowdyCauchyWave

/-! # Reversible Cauchy evolution and conserved residual momentum -/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real
set_option maxHeartbeats 670000

variable {d d' : Data} {φ ψ : Field} {s t r : ℝ}

@[ext] theorem Data.ext (hg : ∀ x : ℝ, d.g x = d'.g x) (hp : ∀ x : ℝ, d.p x = d'.p x) :
    d = d' := by
  cases d
  cases d'
  simp only [Data.mk.injEq]
  exact ⟨funext hg, funext hp⟩

def Data.momentum (d : Data) : ℝ := ∫ x in 0..2*π, d.p x * deriv d.g x

theorem Trace.circle (h : Trace d s φ) (hf : Periodic φ) (hs : 0 < s) : d.Circle := by
  constructor
  · intro x
    rw [← (h _).1,← (h x).1,hf s hs x]
  · intro x
    rw [← (h _).2,← (h x).2,hf.time s hs x]

theorem Trace.dx_eq (h : Trace d s φ) (x : ℝ) : dx φ (s,x) = deriv d.g x :=
  congrArg (fun j : ℝ → ℝ => deriv j x) (funext fun u => (h u).1)

theorem Trace.charge (h : Trace d s φ) : Gowdy.charge φ s = d.momentum := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [flux,(h x).2,h.dx_eq x]

theorem Trace.eq (h : Trace d t φ) (k : Trace d' t ψ) (ht : 0 < t)
    (e : EqOn φ ψ halfPlane) : d = d' := by
  apply Data.ext
  · intro x
    rw [← (h x).1,← (k x).1,e (show (t,x) ∈ halfPlane from ht)]
  · intro x
    rw [← (h x).2,← (k x).2,dt_congr (fun _ hq => e hq) (t,x) ht]

theorem exists_wave_iff (d : Data) (hs : 0 < s) :
    (∃ φ, Smooth2 φ ∧ Solves φ ∧ Periodic φ ∧ Trace d s φ) ↔ d.Circle := by
  constructor
  · rintro ⟨φ,_,_,hp,h⟩
    exact h.circle hp hs
  · intro hp
    exact ⟨d.solution s, d.solution_c2 hs, d.solution_wave hs, d.solution_period hp hs,
      d.solution_initial hs⟩

def snapshot (hf : Smooth2 φ) (ht : 0 < t) : Data where
  g x := φ (t,x)
  p x := t * dt φ (t,x)
  g2 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hf.at_point (t,x) ht).comp x (f := fun u : ℝ => (t,u))
      (contDiffAt_const.prodMk contDiffAt_id)
  p1 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact contDiffAt_const.mul ((hf.first_t (t,x) ht).comp x (f := fun u : ℝ => (t,u))
      (contDiffAt_const.prodMk contDiffAt_id))

theorem snapshot_trace (hf : Smooth2 φ) (ht : 0 < t) :
    Trace (snapshot hf ht) t φ := fun _ => ⟨rfl,rfl⟩

namespace Data

def flow (d : Data) (hs : 0 < s) (ht : 0 < t) : Data :=
  snapshot (d.solution_c2 hs) ht

theorem flow_trace (d : Data) (hs : 0 < s) (ht : 0 < t) :
    Trace (d.flow hs ht) t (d.solution s) :=
  snapshot_trace _ ht

theorem flow_circle (h : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    (d.flow hs ht).Circle :=
  (d.flow_trace hs ht).circle (d.solution_period h hs) ht

theorem flow_restarts (h : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    EqOn ((d.flow hs ht).solution t) (d.solution s) halfPlane :=
  ((d.flow hs ht).solution_initial ht).unique (d.flow_trace hs ht) ((d.flow hs ht).solution_c2 ht)
    (d.solution_c2 hs) ((d.flow hs ht).solution_wave ht) (d.solution_wave hs)
    ((d.flow hs ht).solution_period (flow_circle h hs ht) ht) (d.solution_period h hs) ht

theorem flow_self (d : Data) (hs : 0 < s) : d.flow hs hs = d :=
  (d.flow_trace hs hs).eq (d.solution_initial hs) hs (fun _ _ => rfl)

theorem flow_comp (h : d.Circle) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    (d.flow hs ht).flow ht hr = d.flow hs hr :=
  ((d.flow hs ht).flow_trace ht hr).eq (d.flow_trace hs hr) hr (flow_restarts h hs ht)

theorem flow_inverse (h : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    (d.flow hs ht).flow ht hs = d := by
  rw [flow_comp h,flow_self]

theorem conserved (h : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    charge (d.solution s) t = d.momentum :=
  (charge_conserved (d.solution_c2 hs) (d.solution_wave hs)
    (d.solution_period h hs) hs ht).trans (d.solution_initial hs).charge

theorem flow_momentum (h : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    (d.flow hs ht).momentum = d.momentum :=
  (d.flow_trace hs ht).charge.symm.trans (conserved h hs ht)

end Data
#print axioms Data.ext
#print axioms Trace.circle
#print axioms Trace.dx_eq
#print axioms Trace.charge
#print axioms Trace.eq
#print axioms exists_wave_iff
#print axioms snapshot_trace
#print axioms Data.flow_trace
#print axioms Data.flow_circle
#print axioms Data.flow_restarts
#print axioms Data.flow_self
#print axioms Data.flow_comp
#print axioms Data.flow_inverse
#print axioms Data.conserved
#print axioms Data.flow_momentum
end ADM.Gowdy.Cauchy
