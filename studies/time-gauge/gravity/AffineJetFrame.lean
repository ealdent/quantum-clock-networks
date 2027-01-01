import AffineJetTaylor

/-! # The eighth-order frame correction depends on only four derivatives of the moving frame -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
open scoped ContDiff
set_option maxHeartbeats 800000

variable {S : Type*} [NormedRing S] [NormedAlgebra ℝ S] {m n k : ℕ} {F G U V : ℝ → S}

theorem lower {R : Type*} [Ring R] {A B : R[X]} (h : Same n A B) (e : k ≤ n) :
    Same k A B := fun i hi => h i (hi.trans e)

theorem move_inverse {R : Type*} [Ring R] {A B U : R[X]} (h : Inverts k A U)
    (e : Same k A B) : Inverts k B U :=
  ⟨((Same.refl _ _).mul e.symm).trans h.left,(e.symm.mul (Same.refl _ _)).trans h.right⟩

def frame (k : ℕ) (F : ℝ → S) (u : Sˣ) : S :=
  ((2*k).factorial:ℝ) • coordinate k (2*k) (jet (2*k) F) (inverse k (jet (2*k) F) u)

theorem frame_product (k : ℕ) (f : ContDiff ℝ (2*k:ℕ) F) (g : ContDiff ℝ (2*k:ℕ) G)
    (u v : Sˣ) (hf : F 0 = ↑u) (hg : G 0 = ↑v) :
    frame k (G*F) (v*u) = ((2*k).factorial:ℝ) •
      coordinate k (2*k) (jet (2*k) G * jet (2*k) F)
        (inverse k (jet (2*k) G * jet (2*k) F) (v*u)) := by
  have e := jet_mul _ g f
  have u₁ := inverts_inverse k (jet (2*k) (G*F)) (v*u) (by rw [jet_zero,Pi.mul_apply,hf,hg]; rfl)
  have u₂ := inverts_inverse k (jet (2*k) G * jet (2*k) F) (v*u)
    (by rw [mul_coeff_zero,jet_zero,jet_zero,hf,hg]; rfl)
  rw [frame,coordinate,coordinate,lower_inverse u₁ u₂ (lower e (by omega))]
  exact congrArg (fun a : S => ((2*k).factorial:ℝ) • a)
    (((Same.refl _ _).mul e) _ le_rfl)

theorem shift_gain {F' : ℝ → S} (k : ℕ) (f : ContDiff ℝ (2*k:ℕ) F)
    (f' : ContDiff ℝ (2*k:ℕ) F') (g : ContDiff ℝ (2*k:ℕ) G)
    (u v : Sˣ) (hf : F 0 = ↑u) (hg : G 0 = ↑v)
    (e : ∀ i ≤ k, iteratedDeriv i F 0 = iteratedDeriv i F' 0) :
    frame k (G*F) (v*u) - frame k F u = frame k (G*F') (v*u) - frame k F' u := by
  have hf' : F' 0 = ↑u := by simpa only [iteratedDeriv_zero,hf] using (e 0 (Nat.zero_le _)).symm
  rw [frame_product k f g u v hf hg,frame_product k f' g u v hf' hg,frame,frame,
    ← smul_sub,← smul_sub]
  have he : Same k (jet (2*k) F) (jet (2*k) F') := by
    intro i hi
    have h : i ≤ 2*k := by omega
    rw [coeff_jet _ h,coeff_jet _ h,e i hi]
  have h₁ := inverts_inverse k (jet (2*k) F) u (by rw [jet_zero,hf])
  have h₂ := inverts_inverse k (jet (2*k) F') u (by rw [jet_zero,hf'])
  have h₃ := inverts_inverse k (jet (2*k) G * jet (2*k) F) (v*u)
    (by rw [mul_coeff_zero,jet_zero,jet_zero,hf,hg]; rfl)
  have h₄ := inverts_inverse k (jet (2*k) G * jet (2*k) F') (v*u)
    (by rw [mul_coeff_zero,jet_zero,jet_zero,hf',hg]; rfl)
  rw [gain_low h₁ h₃ h₂ h₄ he (by omega : 2*k ≤ 2*k+1)]

#print axioms frame_product
#print axioms shift_gain
end ADM.AffineJet
