import GowdyCrossRecoverBase
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Regularity, periodicity and traces of the four null components -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

theorem initial_c1 (s : ℝ) (d e : Cauchy.Data) (i : Face) :
    ContDiff ℝ 1 (initial s d e i) := by
  have hd : ContDiff ℝ 1 (deriv d.g) := d.g2.deriv'
  have he : ContDiff ℝ 1 (deriv e.g) := e.g2.deriv'
  have hg : ContDiff ℝ 1 d.g := d.g2.of_le (by norm_num)
  unfold initial
  by_cases hi : i.2 = true
  · simp only [if_pos hi]
    exact ((d.p1.div_const s).sub contDiff_const).sub (contDiff_const.mul hd)
  simp only [if_neg hi]
  exact (hg.sub contDiff_const).exp.mul ((e.p1.div_const s).sub (contDiff_const.mul he))

private theorem periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro x
  rw [← deriv_comp_add_const f (2*π) x,show (fun y => f (y+2*π)) = f from funext hf]

theorem initial_periodic (s : ℝ) (hd : d.Circle) (he : e.Circle) (i : Face) :
    Function.Periodic (initial s d e i) (2*π) := by
  intro x
  simp only [initial,hd.1 x,hd.2 x,he.2 x,periodic_deriv hd.1 x,periodic_deriv he.1 x]

theorem initial_valid (s : ℝ) (hd : d.Circle) (he : e.Circle) :
    Initial (initial s d e) :=
  ⟨fun i => (initial_c1 s d e i).continuous,initial_periodic s hd he⟩

theorem fields_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (i : Face) :
    Smooth1 (fields φ ψ i) := by
  intro p hp
  have hd : ContDiffAt ℝ 1 φ p := (hφ.at_point p hp).of_le (by norm_num)
  unfold fields
  by_cases hi : i.2 = true
  · simp only [if_pos hi]
    exact ((hφ.first_t p hp).sub (contDiffAt_const.div contDiffAt_fst hp.ne')).sub
      (contDiffAt_const.mul (hφ.first_x p hp))
  simp only [if_neg hi]
  exact (hd.sub (contDiffAt_fst.log hp.ne')).exp.mul
    ((hψ.first_t p hp).sub (contDiffAt_const.mul (hψ.first_x p hp)))

theorem fields_periodic (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hfp : Periodic φ) (hgp : Periodic ψ) (i : Face) : Periodic (fields φ ψ i) := by
  intro t ht x
  simp only [fields,hfp t ht x,hfp.time t ht x,hfp.space hφ.regular t ht x,
    hgp.time t ht x,hgp.space hψ.regular t ht x]

theorem trace_starts (hs : 0 < s) (ht : Trace s d e φ ψ) :
    Starts (fields φ ψ) s (initial s d e) := by
  have hd : (fun x => φ (s,x)) = d.g := funext fun x => (ht x).1
  have he : (fun x => ψ (s,x)) = e.g := funext fun x => (ht x).2.2.1
  intro i x
  have hdx : dx φ (s,x) = deriv d.g x := congrArg (fun f => deriv f x) hd
  have hex : dx ψ (s,x) = deriv e.g x := congrArg (fun f => deriv f x) he
  rw [fields,initial,hdx,hex,(ht x).1,← (ht x).2.1,← (ht x).2.2.2,
    mul_div_cancel_left₀ _ hs.ne',mul_div_cancel_left₀ _ hs.ne']

theorem Waves.smooth (h : Waves φ ψ) : ∀ i, Smooth1 (fields φ ψ i) :=
  fields_smooth h.phi h.psi

theorem Waves.periodic (h : Waves φ ψ) : ∀ i, Periodic (fields φ ψ i) :=
  fields_periodic h.phi h.psi h.period_phi h.period_psi

theorem Waves.initial_eq (_h : Waves φ ψ) (hs : 0 < s) (ht : Trace s d e φ ψ) :
    Starts (fields φ ψ) s (initial s d e) :=
  trace_starts hs ht

#print axioms initial_c1
#print axioms initial_periodic
#print axioms initial_valid
#print axioms fields_smooth
#print axioms fields_periodic
#print axioms trace_starts
#print axioms Waves.smooth
#print axioms Waves.periodic
#print axioms Waves.initial_eq

end ADM.Gowdy.Cross.Char
