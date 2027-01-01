import TorusLapseGauge
import LatticeChartAnalytic

/-! # Stability measured relative to any TT predictor

A free leading wave can be removed from the source budget. The lapse
change, the shift, and the residual metric rate then cost only the size
of the non-TT remainder. -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped ContDiff

theorem estimate_modulo {h Y Z T : Tensor R} {n : ℝ} {f : R} {X : Vec R}
    (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (hu : Free (output h Y Z f X)) (ht : Free T) :
    (1 - 297*n)^2 * energy f X ≤ avg (pair (Y-T) (Y-T)) := by
  apply estimated hh hn hs ha hz
  rw [output,← add_sub_assoc]
  exact free_difference hu ht

theorem Bounded.analytic {f : Family E} {X : E → Vec R} {r : ℝ}
    (hu : Bounded f X r) (c : ℝ) :
    ContDiff ℝ ω (fun y : E × Point => eval y.2 (lapse c (f y.1))) ∧
      (∀ i, ContDiff ℝ ω (fun y : E × Point => eval y.2 (X y.1 i))) ∧
      ∀ i j, ContDiff ℝ ω (fun y : E × Point => eval y.2 (chart.d i (X y.1 j))) := by
  refine ⟨?_,fun i => (hu.shift i).analytic,fun i j => (hu.der i j).analytic⟩
  have hc : Cost (fun _ : E => (-4/c:ℝ) • (1:R)) (|-4/c| * 1) := Cost.one.scale _
  have he := Cost.analytic ((lapse_cost c hu.scalar).add hc)
  simpa only [Pi.add_apply,sub_add_cancel] using he

theorem output_bound {h Y Z : Mat E} {ε b : ℝ} {f : Family E} {X : E → Vec R}
    (hs : ε ≤ 1/1000) (hh : Mcost h ε)
    (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost Y b) (hz : Mcost Z ε) (hu : Bounded f X (96*b)) :
    Mcost (fun s => output (h s) (Y s) (Z s) (f s) (X s)) (290*b) := by
  have h0 : Budget (f,X) (96*b) := hu
  have h1 := (h0.flat.add (error_cost hh hd hz h0)).add hy
  have h2 : 3*(96*b) + 10*(96*b)*ε + b ≤ 290*b := by
    nlinarith [hy.nonneg,mul_le_mul_of_nonneg_left hs hy.nonneg]
  exact h1.mono h2

theorem physical_modulo {h B T : Mat E} {c ε b : ℝ}
    (hc : c ≠ 0) (hb : 0 < b) (hb' : b ≤ 1/1000) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost ((-4/c : ℝ) • B - T) b) (hz : Mcost (h + (-2/c : ℝ) • B) ε)
    (sh : ∀ s, Sym (h s)) (sb : ∀ s, Sym (B s)) (ht : ∀ s, Free (T s)) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*b) ∧
      Mcost (fun s => tangent c (h s) (B s) (lapse c (f s)) (X s) - T s) (290*b) ∧
      ∀ s, (∀ x, c * eval x (lapse c (f s)) < 0) ∧
        Free (tangent c (h s) (B s) (lapse c (f s)) (X s)) := by
  have sy (s : E) : Sym (((-4/c : ℝ) • B - T) s) := by
    intro i j
    simp only [Pi.sub_apply,Pi.smul_apply,(sb s) i j,(ht s).sym i j]
  obtain ⟨f,X,hf,hu⟩ := solve_bound hb hs hh hd hy hz sh sy
    (fun s => LatticeLift.sym_plus (sh s) (LatticeLift.sym_scale (sb s) _))
  have he (s : E) : tangent c (h s) (B s) (lapse c (f s)) (X s) - T s =
      output (h s) (((-4/c : ℝ) • B - T) s) ((h + (-2/c : ℝ) • B) s) (f s) (X s) := by
    rw [tangent,physical_eq hc,output_eq,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.smul_apply]
    abel
  refine ⟨f,X,hf,?_,fun s => ⟨lapse_sign hc hb' hf.scalar s,?_⟩⟩
  · simp_rw [he]
    exact output_bound hs hh hd hy hz hf
  · have hk := (hu s).add (ht s)
    rw [← output_eq,← he,sub_add_cancel] at hk
    exact hk

#print axioms estimate_modulo
#print axioms Bounded.analytic
#print axioms physical_modulo
end ADM.Quantum.TorusLapse
