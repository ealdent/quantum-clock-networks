import SliceAdmissibleRealizeRead

/-! # Direction reversal on the actual Hilbert-valued tests -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Both
open Shift (H)
open scoped InnerProductSpace


variable {b : Bundle} {A : Surface} {p : C(Label b,ℝ)} {v : H}
  {d : Label b → Surface} {Ψ : Surface → H} {S : Finset X} {P Q : X → ℝ}

theorem even_row (hd : Along Ψ A d p v) (he : ∀ ξ, d (false,ξ) = d (true,ξ)) :
    (device b).avg p v = (instrument b).avg (side b true p) v := by
  by_cases hv : v = 0
  · simp [hv]
  refine congrArg (fun T : Op H => T v) (even_avg p ?_)
  ext ξ
  have h := hd (false,ξ)
  rw [he] at h
  exact smul_left_injective ℝ hv (h.unique (hd (true,ξ)))

theorem odd_row (hd : Along Ψ A d p v) (he : ∀ ξ, d (false,ξ) = -d (true,ξ)) :
    (device b).avg p v = sign ((instrument b).avg (side b true p) v) := by
  by_cases hv : v = 0
  · simp [hv]
  refine congrArg (fun T : Op H => T v) (odd_avg p ?_)
  ext ξ
  have hp : HasDerivAt (fun t => Ψ (line A (d (true,ξ)) t)) (p (true,ξ) • v) (-0) := by
    rw [neg_zero]
    exact hd (true,ξ)
  have hn : HasDerivAt (fun t => Ψ (line A (d (false,ξ)) t)) ((-p (true,ξ)) • v) 0 := by
    rw [he]
    simpa only [Function.comp_def,line,neg_smul,smul_neg,one_smul] using
      (hp.scomp (h:=fun s => -s) (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg)
  exact smul_left_injective ℝ hv ((hd (false,ξ)).unique hn)

def generator (b : Bundle) (h : ℝ) (hp : Regular S ℝ P) : Module.End ℂ ↥(full b S) :=
  grade b S * Direct.gen b h hp (regular_zero S)

theorem bracket (b : Bundle) (h : ℝ) (hp : Regular S ℝ P) (hq : Regular S ℝ Q) :
    generator b h hp * generator b h hq - generator b h hq * generator b h hp =
      Direct.raised b h hp (regular_zero S) hq (regular_zero S) := by
  have prod {M N : X → ℝ} (hm : Regular S ℝ M) (hn : Regular S ℝ N) :
      generator b h hm * generator b h hn =
        Direct.gen b h hm (regular_zero S) * Direct.gen b h hn (regular_zero S) := by
    unfold generator
    rw [(grade_commute b h hm).eq,mul_assoc,←mul_assoc (grade b S) (grade b S),
      grade_sq,one_mul]
  rw [prod,prod,Direct.hypersurface]

theorem normal_along (h : ℝ) (hp : Regular S ℝ P) (w : ↥(full b S)) (hg : Good b.patch S A)
    (hd : Along w.val A (fun ξ => deform (geometry b ξ) P 0 A) p v) :
    (generator b h hp w).val A = (-Complex.I * (h:ℂ)) • (device b).avg p v := by
  have hu : Along w.val A (fun ξ => deform (frames b ξ) P 0 A) (side b true p) v :=
    fun ξ => hd (true,ξ)
  change sign ((Direct.gen b h hp (regular_zero S) w).val A) = _
  rw [gen_along h hp (regular_zero S) w hg hu,map_smul,
    odd_row hd (fun ξ => neg_deform ξ P A)]

theorem shift_along (h : ℝ) (hp : Regular S ℝ P) (hq : Regular S ℝ Q)
    (w : ↥(full b S)) (hg : Good b.patch S A)
    (hd : Along w.val A (fun ξ => compose (geometry b ξ) P 0 Q 0 A) p v) :
    (Direct.raised b h hp (regular_zero S) hq (regular_zero S) w).val A =
      (h:ℂ)^2 • (device b).avg p v := by
  have hu : Along w.val A (fun ξ => compose (frames b ξ) P 0 Q 0 A) (side b true p) v :=
    fun ξ => hd (true,ξ)
  rw [raised_along h hp (regular_zero S) hq (regular_zero S) w hg hu,
    even_row hd (fun ξ => same_raised ξ P Q A)]

#print axioms even_row
#print axioms odd_row
#print axioms bracket
#print axioms normal_along
#print axioms shift_along

end Both
end ADM.Slice.LocalAction.Realize
