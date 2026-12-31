import SliceSampleGen
import Mathlib.Tactic.Abel

/-! # Binary sampling. The exact defect before any limiting argument -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Pair
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {N M : X → ℝ} {B C : X → X}

/-- A binary measurement, with Q assigned to the first branch. -/
def weights (Q : Op E) : Bool → Op E
  | false => Q
  | true => 1 - Q

/-- The actual generator for a single history on the common patch. -/
def branch (b : Direct.Bundle) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(domain b.patch S E) :=
  generator E h (Direct.Bundle.point (b.inside t) hn hb)

def contrast (b : Direct.Bundle) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : Bool → ℝ) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(domain b.patch S E) :=
  branch b E (r false) h hn hb - branch b E (r true) h hn hb

variable (b : Direct.Bundle) (Q : Op E) (r : Bool → ℝ) (h : ℝ)
  (hn : Regular S ℝ N) (hb : Regular S X B) (hm : Regular S ℝ M) (hc : Regular S X C)

def anomaly : Module.End ℂ ↥(domain b.patch S E) :=
  gen b (weights Q) r h hn hb * gen b (weights Q) r h hm hc -
    gen b (weights Q) r h hm hc * gen b (weights Q) r h hn hb -
    raised b (weights Q) r h hn hb hm hc

private theorem ordered_algebra (F : Bool → Bool → E) :
    (∑ i, ∑ j, (weights Q i * weights Q j) (F i j)) =
      (∑ i, weights Q i (F i i)) -
        (Q-Q*Q) ((F false false - F true false) - (F false true - F true true)) := by
  simp only [Fintype.sum_bool,weights,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]
  abel

theorem ordered :
    gen b (weights Q) r h hn hb * gen b (weights Q) r h hm hc =
      (∑ i, (post b.patch S (weights Q i) : Module.End ℂ ↥(domain b.patch S E)) *
        (branch b E (r i) h hn hb * branch b E (r i) h hm hc)) -
      (post b.patch S (Q-Q*Q) : Module.End ℂ ↥(domain b.patch S E)) *
        (contrast b E r h hn hb * contrast b E r h hm hc) := by
  apply LinearMap.ext
  intro Ψ
  rw [gen_mul_apply,LinearMap.sub_apply,LinearMap.sum_apply]
  apply Subtype.ext
  funext A
  simp only [contrast,Module.End.mul_apply,LinearMap.sub_apply,map_sub,
    Submodule.coe_sub,Submodule.coe_sum,Pi.sub_apply,Finset.sum_apply,post_apply]
  simpa only [map_sub] using (ordered_algebra Q fun i j =>
    (branch b E (r i) h hn hb (branch b E (r j) h hm hc Ψ)).val A)

private theorem diag_bracket :
    (∑ i, (post b.patch S (weights Q i) : Module.End ℂ ↥(domain b.patch S E)) *
      (branch b E (r i) h hn hb * branch b E (r i) h hm hc)) -
    (∑ i, (post b.patch S (weights Q i) : Module.End ℂ ↥(domain b.patch S E)) *
      (branch b E (r i) h hm hc * branch b E (r i) h hn hb)) =
    raised b (weights Q) r h hn hb hm hc := by
  apply LinearMap.ext
  intro Ψ
  rw [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Finset.sum_sub_distrib,raised_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Module.End.mul_apply]
  rw [← map_sub]
  apply congrArg (post b.patch S (weights Q i))
  exact LinearMap.congr_fun (generator_bracket E h (Direct.Bundle.point (b.inside (r i)) hn hb)
      (Direct.Bundle.point (b.inside (r i)) hm hc)
      (Direct.Bundle.move (Direction.compose (b.chart (r i)) hn hb hm hc))
      (fun _ hg => bracket_germ (f:=b.chart (r i)) hg hn hb hm hc)) Ψ

/-- The discrepancy between the sampled bracket and the sampled inverse
metric factors into the idempotence defect and the bracket of differences. -/
theorem factor :
    anomaly b Q r h hn hb hm hc =
      -((post b.patch S (Q-Q*Q) : Module.End ℂ ↥(domain b.patch S E)) *
        (contrast b E r h hn hb * contrast b E r h hm hc -
         contrast b E r h hm hc * contrast b E r h hn hb)) := by
  rw [anomaly,ordered b Q r h hn hb hm hc,ordered b Q r h hm hc hn hb]
  rw [← diag_bracket b Q r h hn hb hm hc]
  apply LinearMap.ext
  intro Ψ
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,map_sub]
  abel

#print axioms ordered
#print axioms factor
end ADM.Slice.Sample.Binary
