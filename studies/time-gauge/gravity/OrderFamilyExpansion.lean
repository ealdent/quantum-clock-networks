import OrderFamilyWeights

/-! # The leading coefficient and the next possible degrees -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {δ : ℕ → ℤ} {n : ℤ} {v : E}

theorem expanded (B : Theory) (N : R)
    (h : Projection.Eigen (sweep δ) (-1/3) n v) (t : ℝ) :
    view (sweep δ t (act (B.op N) v)) =
      amp n t • readout (leading B) N v +
      amp (n+2) t • readout (second B) N v +
      amp (n+3) t • readout (third B) N v +
      amp (n+4) t • readout (fourth B) N v +
      amp (n+6) t • readout (sixth B) N v := by
  funext j z
  change (sweep δ t (act (B.op N) v) j).val z = _
  rw [action_at B N h,powers]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,w_add,w_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,readout,amp,char_add]
  ring

theorem remainder_spectrum (B : Theory) (N : R)
    (h : Projection.Eigen (sweep δ) (-1/3) n v) :
    Spectrum (-1/3) (fun k => n + 2 ≤ k) (fun t =>
      view (sweep δ t (act (B.op N) v)) - amp n t • readout (leading B) N v) := by
  have e (a b c d u : Output) : a+b+c+d+u-a = b+c+d+u := by abel
  simp only [expanded B N h,e]
  exact (((Spectrum.term _ (j := n+2) (by omega)).add
    (Spectrum.term _ (j := n+3) (by omega))).add (Spectrum.term _ (j := n+4) (by omega))).add
    (Spectrum.term _ (j := n+6) (by omega))

theorem full_spectrum (B : Theory) (N : R)
    (h : Projection.Eigen (sweep δ) (-1/3) n v) :
    Spectrum (-1/3) (fun k => n ≤ k) (fun t => view (sweep δ t (act (B.op N) v))) := by
  have w := (remainder_spectrum B N h).mono (Q' := fun k => n ≤ k)
    (fun _ h' => by omega)
  have l : Spectrum (-1/3) (fun k => n ≤ k)
      (fun t => amp n t • readout (leading B) N v) := Spectrum.term _ (le_refl n)
  simpa only [sub_add_cancel] using w.add l

#print axioms expanded
#print axioms remainder_spectrum
#print axioms full_spectrum
end Family
end Order

end ADM.Quantum.Response
