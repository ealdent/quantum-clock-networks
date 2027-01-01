import GowdyCrossVolumeFormHamiltonian

/-! # ADM one-form in shifted wave variables

The geometric log volume gives the momentum term directly. There is
no endpoint correction in this chart, even when the area varies.
-/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter
open scoped Topology

def node (l T : ℝ → ℝ) (f h g : ℝ → Field) (x b : ℝ) :=
  log (volume (l b) (f b) (h b) (g b) (T b,x))

def qRate (l T : ℝ → ℝ) (f : ℝ → Field) (a x : ℝ) :=
  deriv (fun b => shiftedQ (l b) (f b) (T b,x)) a

def readout (l T : ℝ → ℝ) (f h g : ℝ → Field) (b : ℝ) :=
  geometric (l b) (l b*T b) (f b) (h b) (g b)

variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {ε a x dl dT df dh dg : ℝ}

theorem node_eq (ht : 0 < T a) (hL : 0 < l a) (f h g : ℝ → Field) (x : ℝ) :
    node l T f h g x a = log (l a*T a) + log (l a)/2 + (g a (T a,x)-f a (T a,x))/2 := by
  simpa only [node,mul_div_cancel_left₀ _ hL.ne'] using
    log_volume hL (mul_pos hL ht) (f a) (h a) (g a) x

theorem node_rate (ht : 0 < T a) (hL : 0 < l a) (h : ℝ → Field)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    HasDerivAt (node l T f h g x)
      ((dl*T a + l a*dT)/(l a*T a) + dl/l a/2 + (dg-df)/2) a := by
  refine ((((hl.mul hT).log (mul_pos hL ht).ne').add ((hl.log hL.ne').div_const 2)).add
    ((hg.sub hf).div_const 2)).congr_of_eventuallyEq ?_
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hL),
    hT.continuousAt.eventually (lt_mem_nhds ht)] with b hb hb'
  exact node_eq hb' hb f h g x

theorem local_form (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (he : Equations (f a) (h a) (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f h g a x =
      shiftedP ε (l a) (f a) (T a,x) * qRate l T f a x +
        M ε (l a) (f a) (h a) (T a,x) * yVelocity T h a x -
      2*ε*l a * deriv (node l T f h g x) a -
      logGenerator ε (l a) (f a) (h a) (T a,x) * deriv (fun b => log (l b*T b)) a := by
  have hq : qRate l T f a x = df + dl / l a := (hf.add (hl.log hL.ne')).deriv
  have hr : deriv (fun b => log (l b*T b)) a =
      (dl * T a + l a * dT) / (l a * T a) := ((hl.mul hT).log (mul_pos hL ht).ne').deriv
  rw [pullback ε ht hL hφ hψ hγ hl hT hf hh hg,hq,yVelocity,hh.deriv,
    (node_rate ht hL h hl hT hf hg).deriv,logGenerator_on_solution hε hL he ht,
    hr,shiftedP,M,ArealForm.E]
  dsimp only
  field_simp
  ring

theorem readout_rate (ha : 0 < a) (hL : 0 < l a) (hl : ContinuousAt l a)
    (hs : Smooth1 (fun z => node l T f h g z.2 z.1)) :
    HasDerivAt (readout l T f h g)
      ((∫ x in 0..2*π, deriv (node l T f h g x) a) / (2*π)) a := by
  have h₀ : HasDerivAt (fun b => ∫ x in 0..2*π, node l T f h g x b)
      (∫ x in 0..2*π, deriv (node l T f h g x) a) a := by
    simpa only [total,zero_add,dt] using ArealReduction.total_rate hs ha
  refine (h₀.div_const (2*π)).congr_of_eventuallyEq ?_
  filter_upwards [hl.eventually (lt_mem_nhds hL)] with b hb
  simp only [readout,geometric,node,mul_div_cancel_left₀ _ hb.ne']

#print axioms node
#print axioms qRate
#print axioms readout
#print axioms node_eq
#print axioms node_rate
#print axioms local_form
#print axioms readout_rate

end ADM.Gowdy.Cross.VolumeForm
