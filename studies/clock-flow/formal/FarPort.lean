import ClockFlow.PairedLimit

/-! Apply the paired approximation law to a distant physical port.
The grid may have branching and the tested output may vary with n. -/
noncomputable section
namespace ClockFlow.Prediction
open Real Module Filter Topology Submodule Distance Sustained Mirror
variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}

theorem reflect_weight (p : 0 < q) {n j : ℕ} (h : j ≤ n) :
    Mirror.weight q n j = q^n * (2*Distance.wave (n-j) (pole q)) := by
  rw [Mirror.weight,pole,exterior p]
  have a : q^n = q^j*q^(n-j) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [show 2*n-j = j+((n-j)+(n-j)) by omega,pow_add,pow_add,a]
  field_simp
  ring

theorem add_ground {T : End ℝ Y} {w : Y} {z : ℝ} (h : T w = z • w) (y : Y) (n : ℕ) :
    Distance.act T n (w+y) = Distance.wave n z • w+Distance.act T n y := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Distance.act,Distance.wave,Distance.act,one_smul]
  | one => rw [Distance.act,Distance.wave,Distance.act,map_add,h]
  | more n a b => rw [Distance.act,b,a,Distance.wave,Distance.act,map_add,map_smul,h]; module

structure Port (H : Mirror E ι q) (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  T : End ℝ Y
  g : ι → Y
  e : ι → Y
  B : ℕ → Y →L[ℝ] Y
  L : ℕ → E →L[ℝ] Y
  stationary : ∀ i, T (g i) = pole q • g i
  bounded : ∀ n, detector (B n).toLinearMap
  apart : ∀ i n k, k ≤ n → B n ((T^k) (g i+e i)) = 0
  lifted : ∀ i n j, j ≤ n →
    L n (H.reflect n (H.v i j)) = (2:ℝ) • Distance.act T (n-j) (e i)
  contract : ∀ n z, ‖L n z‖ ≤ ‖z‖

namespace Port
variable {H : Mirror E ι q} (P : Port H Y)

def reduce (n : ℕ) : E →L[ℝ] Y := q^n • (P.B n).comp (P.L n)

theorem read (i : ι) (n j : ℕ) (h : j ≤ n) :
    P.reduce n (H.reflect n (H.v i j)) = -Mirror.weight q n j • P.B n (P.g i) := by
  have l := vanish_act P.T (P.B n).toLinearMap (P.g i+P.e i) (n-j)
    (fun k hk => P.apart i n k (by omega))
  rw [add_ground (P.stationary i),map_add,map_smul,add_eq_zero_iff_neg_eq] at l
  change -(Distance.wave (n-j) (pole q) • P.B n (P.g i)) = P.B n _ at l
  change q^n • P.B n (P.L n _) = _
  rw [P.lifted i n j h,map_smul,← l,reflect_weight H.pos h]
  module

theorem seed_value (n : ℕ) (i : ι) : P.reduce n (H.seed n i) = -P.B n (P.g i) := by
  have p := H.pos
  rw [seed,map_smul,P.read i n 0 (Nat.zero_le _),Mirror.weight,pow_zero,Nat.sub_zero,
    neg_smul,smul_neg,inv_smul_smul₀ (by positivity)]

theorem kill (n : ℕ) : (H.tests n).topologicalClosure ≤ LinearMap.ker (P.reduce n) := by
  apply topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker (P.reduce n))
  rw [tests,span_le]
  rintro _ ⟨i,j,h,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,relation,map_sub,map_smul,
    P.seed_value,P.read i n j h,neg_smul,smul_neg,sub_self]

variable [CompleteSpace E]

theorem residual (n : ℕ) (i : ι) :
    q^n • P.B n (P.L n (H.best n i)) = -P.B n (P.g i) := by
  have k : H.seed n i-H.best n i ∈ (H.tests n).topologicalClosure := by
    rw [← orthogonal_orthogonal_eq_closure]
    exact sub_starProjection_mem_orthogonal (H.seed n i)
  have h := LinearMap.mem_ker.mp (P.kill n k)
  rw [map_sub,P.seed_value,sub_eq_zero] at h
  exact h.symm

end Port
end ClockFlow.Prediction
