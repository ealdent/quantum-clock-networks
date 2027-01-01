import MetricGrade
import ScalarIdeal
import OrderFamilyGap

/-! # Separation of the metric grades after restriction -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

open Family
variable {B : Theory} {n k l : ℤ} {p q : Wave}

abbrev Weight (n : ℤ) (p : Wave) := Eigen geo (-1/3) n p

def Visible (n : ℤ) (p : Wave) := ∃ v, Weight n v ∧ p-v ∈ away

theorem zero_weight (n : ℤ) : Weight n 0 := by intro t; rw [map_zero,smul_zero]

theorem weight_sub (a : Weight n p) (b : Weight n q) : Weight n (p-q) := by
  intro t
  rw [map_sub,a t,b t,smul_sub]

theorem Visible.of_weight (h : Weight n p) : Visible n p :=
  ⟨p,h,by rw [sub_self]; exact away.zero_mem⟩

theorem Visible.of_away (h : p ∈ away) : Visible n p :=
  ⟨0,zero_weight _,by rwa [sub_zero]⟩

theorem Visible.add (h : Visible n p) (e : Visible n q) : Visible n (p+q) := by
  obtain ⟨v,a,hv⟩ := h
  obtain ⟨w,b,hw⟩ := e
  exact ⟨_,a.add b,by rw [add_sub_add_comm]; exact away.add_mem hv hw⟩

theorem Visible.sub (h : Visible n p) (e : Visible n q) : Visible n (p-q) := by
  obtain ⟨v,a,hv⟩ := h
  obtain ⟨w,b,hw⟩ := e
  exact ⟨_,weight_sub a b,by rw [sub_sub_sub_comm]; exact away.sub_mem hv hw⟩

def Later (n : ℤ) (p : Wave) :=
  Spectrum (-1/3) (fun i => n ≤ i) (fun t => away.mkQ (geo t p))

theorem Later.discard (h : p ∈ away) : Later n p := by
  have e (t : ℝ) : away.mkQ (geo t p) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (away_rho t (away_pre t h))
  unfold Later
  simp only [e]
  exact Spectrum.zero

theorem Later.term (d : n ≤ k) (h : Weight k p) : Later n p := by
  unfold Later
  simp only [h _,map_smul]
  exact Spectrum.term _ d

theorem Later.add (h : Later n p) (e : Later n q) : Later n (p+q) := by
  unfold Later
  simp only [map_add]
  exact Spectrum.add h e

theorem Later.neg (h : Later n p) : Later n (-p) := by
  unfold Later
  simp only [map_neg]
  exact Spectrum.map h (-LinearMap.id)

theorem Later.sub (h : Later n p) (e : Later n q) : Later n (p-q) := by
  rw [sub_eq_add_neg]
  exact h.add e.neg

theorem Later.lower (h : Later n p) (d : k ≤ n) : Later k p :=
  Spectrum.mono h (fun _ hi => d.trans hi)

theorem Visible.later (h : Visible n p) (d : k ≤ n) : Later k p := by
  obtain ⟨v,a,b⟩ := h
  simpa only [sub_add_cancel] using (Later.discard b).add (Later.term d a)

theorem separated (h : Weight n p) (e : Later k p) (lt : n < k) : p ∈ away := by
  unfold Later at e
  simp only [h _,map_smul] at e
  exact (Submodule.Quotient.mk_eq_zero _).mp (gap lt e)

#print axioms Visible.sub
#print axioms Visible.later
#print axioms separated

end TensorSeries
end Order

end ADM.Quantum.Response
