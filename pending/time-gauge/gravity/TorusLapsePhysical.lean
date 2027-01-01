import TorusLapseEquation

/-! # The ADM lapse and spatial shift yielding unit log-scale metric velocity -/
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

def lapse (c : ℝ) (f : R) : R := (-4/c:ℝ) • ((1:R) + (1/2:ℝ) • f)

theorem lie_add (X : Vec R) (h k : Tensor R) :
    lie chart X (h+k) = lie chart X h + lie chart X k := by
  funext i j
  simp only [lie,Pi.add_apply,map_add,mul_add,add_mul,Finset.sum_add_distrib]
  abel

theorem physical_eq {c : ℝ} (hc : c ≠ 0) (f : R) (X : Vec R) (h B : Tensor R) :
    lapse c f • ((-c/2:ℝ) • (delta + h) + B) + lie chart X (delta + h) -
        (2:ℝ) • (delta + h) =
      f • (delta : Tensor R) + lie chart X delta + (-4/c:ℝ) • B +
        f • (h + (-2/c:ℝ) • B) + lie chart X h := by
  rw [lie_add]
  funext i j
  apply eval_ext
  intro x
  simp only [lapse,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_add,
    map_mul,map_smul,map_one]
  field_simp
  ring

variable {h B : Mat E} {c ε : ℝ} {f : Family E} {X : E → Vec R}

theorem lapse_scale (c : ℝ) (f : R) :
    lapse c f - (-4/c:ℝ) • (1:R) = (-2/c:ℝ) • f := by
  rw [lapse,smul_add,add_sub_cancel_left,smul_smul]
  congr 1
  ring

theorem lapse_cost (c : ℝ) (hf : Cost f ε) :
    Cost (fun s => lapse c (f s) - (-4/c:ℝ) • (1:R)) (|-2/c| * ε) := by
  simp_rw [lapse_scale]
  exact hf.scale _

theorem lapse_sign (hc : c ≠ 0) (hs : ε ≤ 1/1000) (hf : Cost f (96*ε)) (s : E) (x : Point) :
    c * eval x (lapse c (f s)) < 0 := by
  have he := (abs_le.mp (hf.eval s x)).1
  simp only [lapse,map_smul,map_add,map_one,smul_eq_mul,← mul_assoc c,mul_div_cancel₀ _ hc]
  linarith

theorem physical (hc : c ≠ 0) (he : 0 < ε) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost ((-4/c : ℝ) • B) ε) (hz : Mcost (h + (-2/c : ℝ) • B) ε)
    (sh : ∀ s, Sym (h s)) (sb : ∀ s, Sym (B s)) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*ε) ∧
      ∀ s, (∀ x, c * eval x (lapse c (f s)) < 0) ∧
        Free (lapse c (f s) • ((-c/2:ℝ) • (delta + h s) + B s) +
          lie chart (X s) (delta + h s) - (2:ℝ) • (delta + h s)) := by
  obtain ⟨f,X,hf,ht⟩ := solve he hs hh hd hy hz sh
    (fun s => LatticeLift.sym_scale (sb s) _)
    (fun s => LatticeLift.sym_plus (sh s) (LatticeLift.sym_scale (sb s) _))
  refine ⟨f,X,hf,fun s => ⟨lapse_sign hc hs hf.scalar s,?_⟩⟩
  rw [physical_eq hc]
  exact ht s

#print axioms physical_eq
#print axioms lapse_cost
#print axioms lapse_sign
#print axioms physical
end ADM.Quantum.TorusLapse
