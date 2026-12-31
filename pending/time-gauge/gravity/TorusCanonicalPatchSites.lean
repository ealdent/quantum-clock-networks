import TorusCanonicalFour

/-! # Five spatial points for two local phase differences -/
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

/-- The origin and the two signed increments in each prescribed angle. -/
def Scan.patch (S : Scan p b) (q : ℝ) : Fin 5 → X :=
  ![S.position 0 0,S.position q 0,S.position (-q) 0,S.position 0 q,S.position 0 (-q)]

private theorem shiftAt_small (m : I) {q r : ℝ} (hq : |q| < radius)
    (hr : |r| < radius) (hd : |r-q| < radius) :
    ‖shiftAt m q r‖ < radius := by
  have h : 0 < radius := (abs_nonneg _).trans_lt hq
  rw [pi_norm_lt_iff h]
  intro j
  rw [Real.norm_eq_abs]
  unfold shiftAt
  split_ifs <;> first | exact hq | exact hr | exact hd | simpa using h

theorem Scan.patch_small (S : Scan p b) {m : I} (hm : S.position = shiftAt m)
    (hq : 0 < q) (hr : q < radius) (j : Fin 5) :
    ‖S.patch q j‖ < radius := by
  have h := hq.trans hr
  fin_cases j <;> simp only [Scan.patch,hm,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.zero_eta,Fin.reduceFinMk,Fin.isValue] <;>
    apply shiftAt_small <;> simp [h,abs_of_pos hq,hr]

/-- The second differences supply cosines and the odd differences supply sines. -/
def Scan.patchPhases (S : Scan p b) (q : ℝ) (v : Fin 5 → ℝ) : ℂ × ℂ :=
  (recoverLine S.first.coupling (((v 0-v 1)+(v 0-v 2))/(1-Real.cos q))
      ((v 1-v 2)/Real.sin q),
   recoverLine S.second.coupling (((v 0-v 3)+(v 0-v 4))/(1-Real.cos q))
      ((v 3-v 4)/Real.sin q))

theorem patch_denominators (hq : 0 < q) (hq' : q < π) :
    0 < 1-Real.cos q ∧ 0 < Real.sin q := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hq'.le hq
  rw [Real.cos_zero] at h
  exact ⟨sub_pos.mpr h,Real.sin_pos_of_pos_of_lt_pi hq hq'⟩

theorem Scan.patch_exact (S : Scan p b) (hq : 0 < q) (hq' : q < π) (t : ℝ) :
    S.patchPhases q (fun j => S.mean (S.patch q j) t) =
      (phase t,phase (√2*t)) := by
  obtain ⟨hx,hy⟩ := patch_denominators hq hq'
  rw [Scan.patchPhases,← recover_exact S.first.coupling_ne,← recover_exact S.second.coupling_ne]
  simp only [show S.patch q 0 = S.position 0 0 from rfl,
    show S.patch q 1 = S.position q 0 from rfl,
    show S.patch q 2 = S.position (-q) 0 from rfl,
    show S.patch q 3 = S.position 0 q from rfl,
    show S.patch q 4 = S.position 0 (-q) from rfl,S.mean_eq,sub_zero,sub_neg_eq_add,
    Real.cos_add,Real.cos_sub]
  congr 2 <;> apply (div_eq_iff (by positivity)).mpr <;> ring

#print axioms Scan.patch_small
#print axioms Scan.patch_exact
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
