import SplitSemi
import SplitADM

/-! # Dynamical structure functions of the semiclassical constraint operators -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
open FiniteCut MvPolynomial
open SplitWick.Wave.Cube (Frequency)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
variable {d : ℕ → ℝ}
open SplitADM
variable {q : Data} {t u : SplitLimit.Tree Slot}

/-- The operators have a fixed target Hilbert space even as the grid changes. -/
def action (d : ℕ → ℝ) (q : Data) (t : SplitLimit.Tree Slot) (j : ℕ) (v : CellPoly) :=
  Finite.embed (Semi.raw [t] (d j) (sampled q j) v)

theorem Small.value (hd : Small d) (q : Data) (t : SplitLimit.Tree Slot) (v : CellPoly) :
    Tendsto (fun j => action d q t j v) atTop
      (𝓝 ((t.continuum q:ℂ) • Finite.embed v)) := by
  simpa only [action,classical,List.map_singleton,List.prod_singleton] using hd.continuum [t] q v

/-- Equality of continuum functionals propagates inside products acting on a vector. -/
theorem Small.replace (hd : Small d) (p s : History) (q : Data) (v : CellPoly)
    (e : t.continuum q = u.continuum q) :
    Tendsto (fun j => Finite.embed (Semi.raw (p ++ t :: s) (d j) (sampled q j) v) -
      Finite.embed (Semi.raw (p ++ u :: s) (d j) (sampled q j) v)) atTop (𝓝 0) := by
  have l := (hd.continuum (p ++ t :: s) q v).sub (hd.continuum (p ++ u :: s) q v)
  simpa only [classical,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
    e,sub_self] using l

theorem Small.pairs (hd : Small d) (q : Data) (v : CellPoly) (f g : R) (X Y : Vec R) :
    Tendsto (fun j => action d q (.fork (C f) (C g)) j v) atTop
      (𝓝 ((gen (betaShift f g) q : ℂ) • Finite.embed v)) ∧
    Tendsto (fun j => action d q (.fork (D X) (C f)) j v) atTop
      (𝓝 ((gen (normal (lapseRate X f)) q : ℂ) • Finite.embed v)) ∧
    Tendsto (fun j => action d q (.fork (D X) (D Y)) j v) atTop
      (𝓝 ((gen (shift (chart.br X Y)) q : ℂ) • Finite.embed v)) := by
  have a := hd.value q (.fork (C f) (C g)) v
  have b := hd.value q (.fork (D X) (C f)) v
  have c := hd.value q (.fork (D X) (D Y)) v
  rw [CC] at a
  rw [DC] at b
  rw [DD] at c
  exact ⟨a,b,c⟩

theorem Small.triple (hd : Small d) (q : Data) (f m u : R) (v : CellPoly) :
    Tendsto (fun j => action d q (three f m u) j v) atTop
      (𝓝 (((gen (normal (lapseRate (betaAt q f m) u)) q +
        gen (shift (betaAlong q f m u)) q:ℝ):ℂ) • Finite.embed v)) := by
  rw [← CCC]
  exact hd.value q _ v

theorem Small.after_pair (hd : Small d) (p s : History) (q : Data) (f g : R)
    (t : SplitLimit.Tree Slot) (v : CellPoly) :
    Tendsto (fun j => Finite.embed
      (Semi.raw (p ++ (.fork (.fork (C f) (C g)) t) :: s) (d j) (sampled q j) v) -
      Finite.embed (Semi.raw (p ++ (.fork (B f g) t) :: s) (d j) (sampled q j) v))
      atTop (𝓝 0) :=
  hd.replace p s q v (congrFun (CC_inside f g t) q)

open SplitADM.Probe

/-- A nonzero distinction even on the vacuum input, tested in vector norm. -/
theorem Small.dynamic (hd : Small d) (v : CellPoly) :
    Tendsto (fun j => action d (data 1) (.fork (.fork (C 1) (C (sn 0))) (.leaf traceP)) j v -
      action d (data 1) (.fork (.leaf fixed) (.leaf traceP)) j v) atTop
      (𝓝 ((-14:ℂ) • Finite.embed v)) := by
  have r := hd.value (data 1) (.fork (.fork (C 1) (C (sn 0))) (.leaf traceP)) v
  rw [CC_inside] at r
  have g := r.sub (hd.value (data 1) (.fork (.leaf fixed) (.leaf traceP)) v)
  change Tendsto _ _ (𝓝 ((pb (betaShift 1 (sn 0)) traceP (data 1):ℂ) • Finite.embed v -
    (pb fixed traceP (data 1):ℂ) • Finite.embed v)) at g
  rw [trace_beta,trace_fixed,←sub_smul] at g
  norm_num at g ⊢
  exact g

#print axioms Small.value
#print axioms Small.replace
#print axioms Small.pairs
#print axioms Small.triple
#print axioms Small.after_pair
#print axioms Small.dynamic

end ADM.Split.Semi
