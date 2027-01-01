import ModularTime.AreaLawDirichlet

/-! Finite Parseval identity for the difference of the coefficient sequence, with
both zero extensions kept. It equals the angular mean squared chord. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℕ} {v : ℕ → E}

def angles (v : ℕ → E) (q : ℕ) (t : ℝ) :=
  ∑ i ∈ range q, harmonic (-(i:ℤ)) t • v (i+1)

def edgeList (v : ℕ → E) (q : ℕ) (i : Fin (q+1)) := v (i.val+1)-v i.val

theorem series_range (v : ℕ → E) (n : ℕ) (t : ℝ) :
    series 0 (fun i : Fin n => v i.val) t =
    ∑ i ∈ range n, harmonic (-(i:ℤ)) t • v i := by
  simp only [series,zero_sub]
  exact Fin.sum_univ_eq_sum_range (fun i => harmonic (-(i:ℤ)) t • v i) n

theorem edge_series (h0 : v 0 = 0) (hf : v (q+1)=0) (t : ℝ) :
    series 0 (edgeList v q) t = (1-harmonic (-1) t) • angles v q t := by
  rw [show edgeList v q=(fun i : Fin (q+1) => (fun j => v (j+1)-v j) i.val) from rfl,
    series_range (fun j => v (j+1)-v j),sub_smul,one_smul]
  simp only [smul_sub,sum_sub_distrib]
  rw [sum_range_succ,sum_range_succ' (fun i => harmonic (-(i:ℤ)) t • v i),
    hf,h0,smul_zero,smul_zero,add_zero,add_zero,angles,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [smul_smul,harmonic_add]
  push_cast
  rw [show -((i:ℤ)+1)= -1+ -i by ring]

theorem edge_mean (h0 : v 0=0) (hf : v (q+1)=0) :
    (∫ t, ‖1-harmonic (-1) t‖^2*‖angles v q t‖^2 ∂circle) = Date.difference q v := by
  have h := parseval (edgeList v q)
  simp only [edge_series h0 hf,norm_smul,mul_pow] at h
  exact h.trans (Fin.sum_univ_eq_sum_range (fun i => ‖v (i+1)-v i‖^2) (q+1))

end ModularTime.Gowdy.HistoryReader.Angles
