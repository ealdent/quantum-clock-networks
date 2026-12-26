import ClockFlow.OperatorPrice

/-! The two filters meet across any cut k+l=m. At each excited
eigenvalue the error is one component of a rotation, with no growth
from the number of frequencies, multiplicity or number of layers. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module Real
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   {t x : ℝ} {k l m : ℕ}

theorem rotate (θ : ℝ) (u v : E) :
    ‖sin θ • u - cos θ • v‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  have q := sq_nonneg ‖cos θ • u + sin θ • v‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right] at q
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,norm_eq_abs,mul_pow,sq_abs] at q ⊢
  nlinarith [congrArg (fun z : ℝ => z * (‖u‖^2 + ‖v‖^2)) (sin_sq_add_cos_sq θ)]

theorem cut_point (p : |x| ≤ 1) (e : k+l=m) (u v : E) :
    ‖(wave k x-wave l x*wave m x) • u - wave l x • v‖^2 ≤
      (1-wave m x^2)*‖u‖^2 + ‖v‖^2 := by
  let θ := arccos x
  have q (i : ℕ) : wave i x = cos (i*θ) := by
    conv_lhs => rw [← cos_arccos (abs_le.mp p).1 (abs_le.mp p).2,on_circle]
  have b : (k:ℝ)*θ = (m:ℝ)*θ-(l:ℝ)*θ := by rw [← e]; push_cast; ring
  rw [q,q,q,b,cos_sub,show cos (m*θ)*cos (l*θ)+sin (m*θ)*sin (l*θ) -
    cos (l*θ)*cos (m*θ) = sin (l*θ)*sin (m*θ) by ring,← smul_smul]
  have h := rotate (l*θ) (sin (m*θ) • u) v
  rwa [norm_smul,norm_eq_abs,mul_pow,sq_abs,sin_sq] at h

theorem exterior_increases (p : 1 < t) : StrictMono (fun k => wave k t) := by
  apply strictMono_nat_of_lt_succ
  have b (i : ℕ) : 0 < wave i t ∧ wave i t < wave (i+1) t := by
    induction i with
    | zero => simpa [wave] using p
    | succ i ih =>
      have a := ih.1.trans ih.2
      refine ⟨a,?_⟩
      rw [wave]
      nlinarith [ih.2,mul_pos (sub_pos.mpr p) a]
  exact fun i => (b i).2

theorem exterior_ge (p : 1 < t) (k : ℕ) : 1 ≤ wave k t :=
  (exterior_increases p).monotone (Nat.zero_le k)

namespace Spectrum
variable [Fintype J] (S : Spectrum J E t) (B : End ℝ E) (v a : E)

def aim (k l m : ℕ) :=
  (wave k t * wave m t) • S.P a + wave l t • (v-S.P a)

def mismatch (k l m : ℕ) := wave m t • act S.T k a +
  act S.T l (B (S.input m v a)) - S.aim v a k l m

theorem miss_ground (h : S.P v = v) (k l m : ℕ) :
    S.P (S.mismatch B v a k l m) = -wave l t • S.P (S.error m B v a) := by
  simp only [mismatch,aim,error,map_sub,map_smul,map_add,S.ground_act,S.proj,h,
    S.ground_filtered _ _ _ h]
  module

theorem miss_excited (h : S.P v = v) (k l m : ℕ) (j : J) :
    S.Q j (S.mismatch B v a k l m) = (wave k (S.x j)-wave l (S.x j)*wave m (S.x j)) •
      (wave m t • S.Q j a) - wave l (S.x j) • S.Q j (S.error m B v a) := by
  have r : S.Q j v = 0 := by rw [← h,S.away]
  simp only [mismatch,aim,error,map_sub,map_smul,map_add,S.excited_act,S.away,r,
    S.excited_filtered _ _ _ h]
  module

end Spectrum
end ClockFlow.Distance
