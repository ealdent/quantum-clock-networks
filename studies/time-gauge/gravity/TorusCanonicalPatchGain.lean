import TorusCanonicalPatchSites

/-! # Explicit conditioning of the local phase reconstruction -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Set
open scoped Real
open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal.Smear (Profile)
open Measurement (epoch)
variable {δ q s c a radius ε : ℝ} {p : Profile δ} {b : Slot}
set_option maxHeartbeats 800000

/-- The larger of the losses from even and odd centered differences. -/
def patchCondition (q : ℝ) := max (2/(1-Real.cos q)) (1/Real.sin q)

theorem patchCondition_pos (hq : 0 < q) (hq' : q < π) : 0 < patchCondition q :=
  (div_pos (by norm_num) (patch_denominators hq hq').1).trans_le (le_max_left _ _)

theorem Scan.patchPhases_le (S : Scan p b) (hq : 0 < q) (hq' : q < π)
    {v w : Fin 5 → ℝ} (h : ∀ i, |v i-w i| ≤ ε) :
    dist (S.patchPhases q v) (S.patchPhases q w) ≤ S.gain * (patchCondition q * ε) := by
  obtain ⟨hx,hy⟩ := patch_denominators hq hq'
  have he := (abs_nonneg _).trans (h 0)
  have hs (i j : Fin 5) : |(v i-v j)-(w i-w j)| ≤ 2*ε := by
    rw [sub_sub_sub_comm,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h i) (h j))
  have h2 (i j : Fin 5) :
      |((v 0-v i)+(v 0-v j))/(1-Real.cos q)-((w 0-w i)+(w 0-w j))/(1-Real.cos q)| ≤
        2 * (patchCondition q * ε) := by
    rw [← sub_div,abs_div,abs_of_pos hx,add_sub_add_comm]
    calc
      _ ≤ (2*ε+2*ε)/(1-Real.cos q) := div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add (hs 0 i) (hs 0 j))) hx.le
      _ = 2*(2/(1-Real.cos q)*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he) two_pos.le
  have h1 (i j : Fin 5) :
      |(v i-v j)/Real.sin q-(w i-w j)/Real.sin q| ≤ 2*(patchCondition q*ε) := by
    rw [← sub_div,abs_div,abs_of_pos hy]
    calc
      _ ≤ 2*ε/Real.sin q := div_le_div_of_nonneg_right (hs i j) hy.le
      _ = 2*(1/Real.sin q*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he) two_pos.le
  have hb := mul_nonneg (patchCondition_pos hq hq').le he
  rw [Scan.patchPhases,Scan.patchPhases,Prod.dist_eq,Scan.gain]
  exact max_le ((recover_le (h2 1 2) (h1 1 2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb))
    ((recover_le (h2 3 4) (h1 3 4)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))

def Scan.patchScale (S : Scan p b) : ℝ :=
  (π/4) / ((2/3) * (|S.first.coupling| + |S.second.coupling|))

theorem Scan.patchScale_pos (S : Scan p b) : 0 < S.patchScale := by
  have h := abs_pos.mpr S.first.coupling_ne
  unfold Scan.patchScale
  positivity

theorem Scan.patchScale_bound (S : Scan p b) (t x y : ℝ) :
    |S.patchScale * S.mean (S.position x y) t| ≤ π/4 := by
  rw [abs_mul,abs_of_pos S.patchScale_pos,S.mean_eq,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ)<2/3)]
  have h (z u : ℝ) : |z * Real.cos u| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hne := abs_pos.mpr S.first.coupling_ne
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (h _ _) (h _ _))) (by norm_num : (0:ℝ)≤2/3))
    S.patchScale_pos.le).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

theorem Scan.patch_cap (S : Scan p b) (q t : ℝ) (j : Fin 5) :
    |S.patchScale * S.mean (S.patch q j) t| ≤ π/4 := by
  fin_cases j
  · exact S.patchScale_bound t 0 0
  · exact S.patchScale_bound t q 0
  · exact S.patchScale_bound t (-q) 0
  · exact S.patchScale_bound t 0 q
  · exact S.patchScale_bound t 0 (-q)

#print axioms Scan.patchPhases_le
#print axioms Scan.patchScale_pos
#print axioms Scan.patch_cap
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
