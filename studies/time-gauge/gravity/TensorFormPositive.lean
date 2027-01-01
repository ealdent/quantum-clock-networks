import TensorFormLimit

/-! # Positivity and exact kernel of the boundary Hessian -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {z : ℂ} (v w : Fields J)

theorem positive_entry (hz : 0 ≤ z.re) (i : Index) :
    0 ≤ (entry z v v i).re ∧ (0 < (entry z v v i).re ↔ amplitude i v ≠ 0) := by
  have h := symbol_pos hz (K_pos i)
  rw [entry,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,← sq,mul_pos_iff_of_pos_left h,sq_pos_iff]
  exact ⟨mul_nonneg h.le (sq_nonneg _),Iff.rfl⟩

def Invisible (v : Fields J) := ∀ i, amplitude i v = 0

theorem zero_of_invisible (z : ℂ) (h : Invisible v) : response z v w = 0 := by
  simp only [response,entry,h _,zero_mul,Complex.ofReal_zero,mul_zero,tsum_zero]

theorem positive (hz : 0 ≤ z.re) : 0 ≤ (response z v v).re := by
  rw [response,Complex.re_tsum (convergent v v hz)]
  exact tsum_nonneg (fun i => (positive_entry v hz i).1)

theorem definite (hz : 0 ≤ z.re) : 0 < (response z v v).re ↔ ¬Invisible v := by
  constructor
  · intro h g
    rw [zero_of_invisible v v z g,Complex.zero_re] at h
    exact lt_irrefl _ h
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have e := convergent v v hz
    rw [response,Complex.re_tsum e]
    have s : Summable (fun i => (entry z v v i).re) :=
      e.norm.of_norm_bounded (fun j => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _)
    exact s.tsum_pos (fun j => (positive_entry v hz j).1) i ((positive_entry v hz i).2.mpr hi)

theorem gauge (z : ℂ) (X : Vec R) (u s : R) :
    response z (v + ((tangent X).X (flat 0) + pack (u • delta,s))) w =
      response z v w := by
  apply tsum_congr
  intro i
  rw [entry,entry,map_add,gauge_zero,add_zero]

theorem symmetric_response (z : ℂ) : response z v w = response z w v := by
  apply tsum_congr
  intro i
  rw [entry,entry,mul_comm (amplitude i v)]

#print axioms definite
#print axioms gauge
#print axioms symmetric_response

end ADM.Quantum.TensorForm
