import SliceSampleGen
import SliceSampleProbe

/-! # Convergence of discretized deformations and the independently sampled raised shift -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {ι : Type*} [Fintype ι] {b : Direct.Bundle}
  {P : ι → Op H} {Q : ι → Op Space}
  {Z : ℕ → ↥(domain b.patch S Space)} {Ψ : ↥(domain b.patch S H)}
  (r : ι → ℝ) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

theorem Approaches.apply_gen (hz : Approaches Z Ψ) (hp : ∀ i, Approx (Q i) (P i)) :
    Approaches (fun n => gen b Q r h hn hb (Z n)) (gen b P r h hn hb Ψ) := by
  simp only [gen_apply]
  apply Approaches.total
  intro i
  exact (hz.direction _ _).apply_fiber (hp i)

theorem Approaches.apply_raised (hz : Approaches Z Ψ) (hp : ∀ i, Approx (Q i) (P i)) :
    Approaches (fun n => raised b Q r h hn hb hm hc (Z n))
      (raised b P r h hn hb hm hc Ψ) := by
  simp only [raised_apply]
  apply Approaches.total
  intro i
  exact ((hz.direction _ _).scale _).apply_fiber (hp i)

theorem Approaches.apply_pair (hz : Approaches Z Ψ) (hp : ∀ i, Approx (Q i) (P i)) :
    Approaches (fun n => (gen b Q r h hn hb * gen b Q r h hm hc) (Z n))
      ((gen b P r h hn hb * gen b P r h hm hc) Ψ) :=
  (hz.apply_gen r h hm hc hp).apply_gen r h hn hb hp

#print axioms Approaches.apply_gen
#print axioms Approaches.apply_raised
#print axioms Approaches.apply_pair

end Sample

end ADM.Slice
