import AffineJetFrame

/-! # An explicit lower-jet formula, including the inverse of the moving frame -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
open scoped ContDiff
set_option maxHeartbeats 800000

variable {S : Type*} [NormedRing S] [NormedAlgebra ℝ S] {m n k : ℕ} {F G U V : ℝ → S}

def correction (k : ℕ) (A B : S[X]) (u v : Sˣ) : S :=
  ((2*k).factorial:ℝ) •
    ((cut k (inverse k (B*A) (v*u)) * B - cut k (inverse k A u)) * A).coeff (2*k)

theorem formula (k : ℕ) (f : ContDiff ℝ (2*k:ℕ) F) (g : ContDiff ℝ (2*k:ℕ) G)
    (u v : Sˣ) (hf : F 0 = ↑u) (hg : G 0 = ↑v) :
    frame k (G*F) (v*u) - frame k F u =
      correction k (cut k (jet (2*k) F)) (jet (2*k) G) u v := by
  have a := inverts_inverse k (jet (2*k) F) u (by rw [jet_zero,hf])
  have b := inverts_inverse k (jet (2*k) G * jet (2*k) F) (v*u)
    (by rw [mul_coeff_zero,jet_zero,jet_zero,hf,hg]; rfl)
  have a' := inverts_inverse k (cut k (jet (2*k) F)) u
    (by rw [coeff_cut,if_pos (Nat.zero_le _),jet_zero,hf])
  have b' := inverts_inverse k (jet (2*k) G * cut k (jet (2*k) F)) (v*u)
    (by rw [mul_coeff_zero,coeff_cut,if_pos (Nat.zero_le _),jet_zero,jet_zero,hf,hg]; rfl)
  have he := (cut_same k (jet (2*k) F)).symm
  rw [frame_product k f g u v hf hg,frame,← smul_sub,
    gain a b (by omega : 2*k ≤ 2*k+1),lower_inverse a a' he,
    lower_inverse b b' ((Same.refl _ _).mul he)]
  rfl

theorem higher_const (a : S) (n : ℕ) :
    iteratedDeriv (n+1) (fun _ : ℝ => a) = fun _ => 0 := by
  induction n with
  | zero => rw [iteratedDeriv_succ,iteratedDeriv_zero,deriv_const']
  | succ n ih => rw [iteratedDeriv_succ,ih,deriv_const']

theorem jet_const (a : S) (m : ℕ) :
    Same m (jet m (fun _ => a)) (C a) := by
  intro i hi
  cases i with
  | zero => rw [jet_zero,coeff_C_zero]
  | succ i =>
    rw [coeff_jet _ hi,higher_const]
    simp

theorem jet_inverse (k m : ℕ) (h : k ≤ m) (f : ContDiff ℝ m F) (u : ContDiff ℝ m U)
    (l : ∀ t, U t * F t = 1) (r : ∀ t, F t * U t = 1) :
    Inverts k (jet m F) (jet m U) := by
  constructor
  · refine lower ((jet_mul _ u f).symm.trans ?_) h
    rw [show U * F = fun _ => 1 from funext l]
    simpa only [map_one] using jet_const (1:S) m
  · refine lower ((jet_mul _ f u).symm.trans ?_) h
    rw [show F * U = fun _ => 1 from funext r]
    simpa only [map_one] using jet_const (1:S) m

theorem frame_by_inverse (k : ℕ) (f : ContDiff ℝ (2*k:ℕ) F)
    (h : ContDiff ℝ (2*k:ℕ) U) (u : Sˣ) (hf : F 0 = ↑u)
    (l : ∀ t, U t * F t = 1) (r : ∀ t, F t * U t = 1) :
    frame k F u =
      ((2*k).factorial:ℝ) • ((cut k (jet (2*k) U)) * jet (2*k) F).coeff (2*k) := by
  have hi := jet_inverse k (2*k) (by omega) f h l r
  rw [frame,coordinate,(inverts_inverse k _ u (by rw [jet_zero,hf])).unique hi]

#print axioms formula
#print axioms jet_const
#print axioms jet_inverse
#print axioms frame_by_inverse
end ADM.AffineJet
