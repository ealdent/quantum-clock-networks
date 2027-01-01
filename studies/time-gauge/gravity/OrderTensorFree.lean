import OrderTensorCompare
import OrderTensorPotential
import TensorPacket

/-! # Removing the scalar interaction on the invariant ideal -/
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

variable {j : ℤ} {a : L}

theorem good (h : ShiftsScalar j (mult a)) (d : j = 0 ∨ 2 ≤ j) :
    Compares (mult a) (mult a) :=
  .self (fun _ k => safe_mult h d k) (fun _ k => away_mult h d k)

theorem drop (h : ShiftsScalar j (mult a)) (d : 2 ≤ j) : Compares (mult a) 0 :=
  Compares.zero (fun _ k => safe_to_away h d k)

theorem mult_real (s : ℝ) (a : L) : mult (s • a) = (s:ℂ) • mult a := by
  rw [mult_smul,show (s:ℂ) = s • (1:ℂ) by rw [Complex.real_smul,mul_one],smul_one_smul]

theorem same_free (N : R) : Compares (mult (HJ.U N)) (mult (HJ.U N)) := by
  have h := (good (gradient_weight N) (Or.inr le_rfl)).sub (good (spatial_R N) (.inl rfl))
  rwa [gradient,mult_add,show ∀ A D : Op, A + D - D = A by intros; module] at h

theorem same_normal (Λ : ℝ) (N : R) :
    Compares (H (Interaction.const 0) Λ N) (H (Interaction.const 0) Λ N) := by
  rw [H_decompose]
  have e : Compares (gravK N) (gravK N) :=
    .self (fun _ k => safe_gravK N k) (fun _ k => away_gravK N k)
  exact (e.add (same_free N)).add ((good (volume_weight N) (.inl rfl)).scale _)

theorem free_normal (B : Theory) (N : R) :
    Compares (H B.u B.Λ N) (H (Interaction.const 0) B.Λ N) := by
  have h (j : ℕ) (hj : 2 ≤ j) (s : ℝ) : Compares (mult (s • power N j)) 0 := by
    rw [mult_real]
    simpa only [smul_zero] using (drop (power_weight N j) (by omega)).scale (s:ℂ)
  have g := (same_normal B.Λ N).add (((h 2 le_rfl (B.κ/2)).add
    (h 3 (by decide) (B.b/6))).add (h 4 (by decide) (B.d/24)))
  rw [zero_add,zero_add,add_zero,H_base B.Λ N (Interaction.const 0),add_assoc] at g
  rw [H_base B.Λ N B.u,H_base B.Λ N (Interaction.const 0),interaction,mult_add,mult_add,mult_add]
  exact g

theorem phase_comparison (B : Theory) :
    Compares ((B.a:ℂ) • mult Conformal.curvature) (M (HJ.correction B.c 0)) := by
  have h : 4 / B.c = -B.a := by
    have e := B.wave
    rw [div_eq_iff (show B.c ≠ 0 from fun x => by rw [x,mul_zero] at e; norm_num at e)]
    linarith
  have w := ((good (spatial_R 1) (.inl rfl)).sub
    (show Compares 0 (mult (gradient 1)) from by
      refine ⟨fun _ _ => safe.zero_mem,(good (gradient_weight 1) (.inr le_rfl)).left,?_⟩
      intro p q _ k _
      rw [LinearMap.zero_apply,zero_sub]
      exact away.neg_mem (safe_to_away (gradient_weight 1) le_rfl k))).scale (B.a:ℂ)
  have u : geomR 1 = Conformal.curvature := by rw [geomR,map_one,one_mul]
  rw [show ∀ A : Op, A - 0 = A by intro; module,gradient,mult_add,u,
    show ∀ A D : Op, A - (D+A) = -D by intros; module] at w
  have cast (r : ℝ) (A : Op) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul, mul_one], smul_one_smul]
  rw [first_correction,h,map_smul,HJ.curvature,M_label,cast,Complex.ofReal_neg,
    show ∀ (r : ℂ) (A : Op), (-r) • A = r • (-A) by intros; module]
  exact w

#print axioms free_normal
#print axioms phase_comparison

end TensorSeries
end Order

end ADM.Quantum.Response
