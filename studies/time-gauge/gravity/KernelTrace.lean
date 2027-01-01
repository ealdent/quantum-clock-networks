import KernelTraceKinetic
import KernelTraceQuadratic

/-! # A positive Hilbert estimate for the full smooth ADM normal

The stronger graph estimate includes the input amplitude as well.
No observations of the kernel on a prescribed spatial graph appear
in the controlling energy. The coefficient is independent of the
split and of the tested wave.
-/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 190000

private theorem combine (k v r A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : k^2 ≤ A*B) :
    r^2 + (-k+v*r)^2 ≤ (1+(A+v^2)) * (r^2+B) := by
  have h := sum_bound ![-k,v*r] ![A,v^2] ![B,r^2]
    (fun i => by fin_cases i; exact ha; exact sq_nonneg _)
    (fun i => by fin_cases i; exact hb; exact sq_nonneg _)
    (fun i => by
      fin_cases i
      · change (-k)^2 ≤ A*B
        rwa [neg_sq]
      · simp [mul_pow])
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  nlinarith only [h,hb]

variable (u : Interaction) (Λ : ℝ) (N : R) (z : Q)

theorem real_split_graph (d : Point) (p : Poly L) :
    region.calculus.val z p ^ 2 +
      region.splitH z (kernel N) (potentialDensity u Λ N) p d ^ 2 ≤
      weight u Λ N z * realEnergy z p :=
  combine _ _ _ _ _ (mul_nonneg traceConstant_pos.le (coeffSize_nonneg N z))
    (size_nonneg z p) (kinetic_bound N z p d)

theorem split_graph (d : Point) (p : Wave) :
    ‖p.val z‖^2 + ‖splitNormal N z u Λ d p‖^2 ≤ weight u Λ N z * energy z p := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  rw [KernelControl.wave_apply,norm_join,splitNormal,Region.splitOperator_wave,energy_eval,mul_add]
  change _ + ‖KernelControl.join _ _‖ ^ 2 ≤ _
  rw [norm_join,add_add_add_comm]
  exact add_le_add (real_split_graph u Λ N z d a) (real_split_graph u Λ N z d b)

theorem split_bound (d : Point) (p : Wave) :
    ‖splitNormal N z u Λ d p‖ ^ 2 ≤ weight u Λ N z * energy z p :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (split_graph u Λ N z d p)

theorem normal_graph (p : Wave) :
    ‖p.val z‖^2 + ‖(H u Λ N p).val z‖^2 ≤ weight u Λ N z * energy z p := by
  rw [← KernelControl.split_zero]
  exact split_graph u Λ N z 0 p

theorem normal_bound (p : Wave) :
    ‖(H u Λ N p).val z‖ ^ 2 ≤ weight u Λ N z * energy z p :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (normal_graph u Λ N z p)

#print axioms real_split_graph
#print axioms split_graph
#print axioms split_bound
#print axioms normal_graph
#print axioms normal_bound
end ADM.Quantum.KernelTrace
