import AffineJetCorrection
import Mathlib.Tactic.Linarith

/-! # First variation of the chart in jet coordinates at the identity -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
open scoped ContDiff
set_option maxHeartbeats 800000

variable {S : Type*} [NormedRing S] [NormedAlgebra ℝ S] {m n k : ℕ} {F G U V : ℝ → S}

def Varies (m : ℕ) (A : ℝ → S[X]) (a : S[X]) : Prop :=
  ∀ i ≤ m, HasDerivAt (fun s => (A s).coeff i) (a.coeff i) 0

variable {A B : ℝ → S[X]} {a b : S[X]}

theorem Varies.mul (f : Varies m A a) (g : Varies m B b) :
    Varies m (fun s => A s * B s) (a * B 0 + A 0 * b) := by
  intro i hi
  simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro u hu
  have e := Finset.mem_antidiagonal.mp hu
  exact (f u.1 (by omega)).mul (g u.2 (by omega))

theorem Varies.cut (f : Varies m A a) (k : ℕ) :
    Varies m (fun s => AffineJet.cut k (A s)) (AffineJet.cut k a) := by
  intro i hi
  simp only [coeff_cut]
  split_ifs with e
  · exact f _ hi
  · exact hasDerivAt_const _ _

theorem identity_rate (hk : k < n) (f : Varies n A a) (g : Varies n B b)
    (e : A 0 = 1) (d : B 0 = 1) :
    HasDerivAt (fun s => coordinate k n (A s) (B s)) (a.coeff n) 0 := by
  have hz : cut k (1:S[X]) = 1 := by
    ext i
    rw [coeff_cut,coeff_one]
    split_ifs <;> first | rfl | omega
  have h := ((g.cut k).mul f) n le_rfl
  rw [d,e,hz,one_mul,mul_one,coeff_add,coeff_cut,if_neg hk.not_ge,zero_add] at h
  exact h

theorem principal_part (hk : 0 < k) (f : Varies (2*k) A a) (g : Varies (2*k) B b)
    (e : A 0 = 1) (d : B 0 = 1) :
    HasDerivAt (fun s => ((2*k).factorial:ℝ) • coordinate k (2*k) (A s) (B s))
      (((2*k).factorial:ℝ) • a.coeff (2*k)) 0 :=
  (identity_rate (by omega : k < 2*k) f g e d).const_smul ((2*k).factorial:ℝ)

#print axioms Varies.mul
#print axioms Varies.cut
#print axioms identity_rate
#print axioms principal_part
end ADM.AffineJet
