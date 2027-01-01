import TorusMetricBudget

/-! # Resolve the lapse and shift simultaneously over an entire constraint patch -/
noncomputable section
namespace ADM.Quantum.TorusMetric
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart LatticeAtlas
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : E → Q} {d : E → ℝ} {A B Y : Mat E} {M D c : ℝ}

open TorusLapse (Bounded lapse)
def rate (z : E → Q) (d : E → ℝ) (P : Mat E) (c : ℝ) :=
  (c/2 : ℝ) • block z d P

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem drift_rate (P : Mat E) (hc : c ≠ 0) (s : E) {r : ℝ}
    (hs : d s = (2/c)*Real.exp (-r)) :
    rate z d P c s = drift r (z s) (P s) := by
  simp only [rate,Pi.smul_apply,block,drift,hs,smul_smul]
  congr 1
  field_simp

theorem rate_bound (w : Patch z d B A M D) (hy : Mcost Y (2*M)) (hc : c ≠ 0) (t : ℝ) :
    Mcost ((t/c : ℝ) • rate z d (B+Y) c) (|t/2| * (D * (2*(108*(3*M))))) := by
  rw [rate,smul_smul,show t/c * (c/2) = t/2 by field_simp]
  exact fun i j => ((budget w hy) i j).scale _

theorem gauge (w : Patch z d B A M D) (hy : Mcost Y (2*M)) (sy : ∀ s, Sym (Y s))
    (hc : c ≠ 0) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*(1/1000)) ∧
      ∀ s, (∀ x, c * eval x (lapse c (f s)) < 0) ∧
        Free (lapse c (f s) • ((-c/2:ℝ) • (delta + A s) + rate z d (B+Y) c s) +
          lie chart (X s) (delta + A s) - (2:ℝ) • (delta + A s)) := by
  have h₁ := small w
  have h₂ := w.factor.nonneg
  have h₃ := w.rad.pos.le
  have h₄ : 0 ≤ D*(2*(108*(3*M))) := by positivity
  have hm : M ≤ 1/1000 := by linarith only [h₁,h₄]
  refine TorusLapse.physical hc (by norm_num) le_rfl (w.control.cost.mono hm)
    (fun i j l => (w.control.gradient i j l).mono hm) ((rate_bound w hy hc (-4)).mono ?_)
    ((w.control.cost.add (rate_bound w hy hc (-2))).mono ?_) ?_ ?_
  · norm_num
    linarith only [h₁,h₃]
  · norm_num
    linarith only [h₁,h₄]
  · intro s i j
    have e := (g (z s)).sq i j
    rw [w.metric] at e
    simp only [Pi.add_apply,delta_sym (R:=R) j i] at e
    apply eval_ext
    intro x
    simpa only [map_add,add_right_inj] using congrArg (eval x) e
  · intro s i j
    have hp : Sym ((B+Y) s) := sym_plus (w.mom s).sym (sy s)
    simp only [rate,block,bend,normal,Pi.smul_apply,Pi.sub_apply,both_sym _ hp i j,(g _).sq i j]

#print axioms drift_rate
#print axioms gauge

end ADM.Quantum.TorusMetric
