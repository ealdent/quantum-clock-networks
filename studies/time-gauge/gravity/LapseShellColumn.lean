import LapseShellIntegrate

/-! # One ray probes just the 00-component of the densitized inverse -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus

namespace Face

def Column (b : Flux) (B : Volume) :=
  ∀ p, B.A p = b.J 0 0 (p * (1+cs 0))

def co (n : ℕ) := line.waves.c (ray n)
def si (n : ℕ) := line.waves.s (ray n)

theorem column_change (b : Flux) (p : R) (h : ∀ j : Fin 3, j ≠ 0 → chart.d j p = 0) :
    line.change b 0 p = - b.J 0 0 (chart.d 0 p * (1+cs 0)) := by
  unfold change
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · change -b.J 0 0 (chart.d 0 p * ((1 + cs 0) * 1)) = _
    rw [mul_one]
  · intro j _ hj
    rw [h j hj,zero_mul,map_zero]

theorem dco (n : ℕ) (i : Fin 3) :
    chart.d i (co n) = -(if i=0 then (n:ℝ) else 0) • si n := by
  change chart.d i (cosine (wave (line.embed (ray n))) 0) = _
  rw [d_cosine]
  congr 2
  fin_cases i <;> simp [wave,line,ray]

theorem dsi (n : ℕ) (i : Fin 3) :
    chart.d i (si n) = (if i=0 then (n:ℝ) else 0) • co n := by
  change chart.d i (sine (wave (line.embed (ray n))) 0) = _
  rw [d_sine]
  congr 1
  fin_cases i <;> simp [wave,line,ray]

theorem change_co {b : Flux} {B : Volume} (h : Column b B) (n : ℕ) :
    line.change b 0 (co n) = n * B.A (si n) := by
  rw [column_change b _ (fun j hj => by rw [dco,if_neg hj,neg_zero,zero_smul]),dco,
    if_pos rfl,smul_mul_assoc,map_smul,smul_eq_mul,neg_mul,neg_neg,h]

theorem change_si {b : Flux} {B : Volume} (h : Column b B) (n : ℕ) :
    line.change b 0 (si n) = -(n * B.A (co n)) := by
  rw [column_change b _ (fun j hj => by rw [dsi,if_neg hj,zero_smul]),dsi,
    if_pos rfl,smul_mul_assoc,map_smul,smul_eq_mul,h]

theorem ray_identity (A : Volume) {b : Flux} {B : Volume} (h : Column b B) (i j : ℕ) :
    line.skew A b 0 (si i) (co j) =
      (j * A.A (si i) * B.A (si j) + i * A.A (co j) * B.A (co i))/2 := by
  rw [skew,change_co h,change_si h]
  ring

/-- Cauchy in the *mode* index gives an ℓ¹ density after division by n+1. -/
theorem ray_bound (A : Volume) {b : Flux} {B : Volume} (h : Column b B) {i j n : ℕ}
    (hi : i ≤ n+1) (hj : j ≤ n+1) :
    |line.skew A b 0 (si i) (co j)| / ((n:ℝ)+1) ≤
      E A i + E A j + E B i + E B j := by
  let H := (n:ℝ)+1
  have hp : 0 < H := by unfold H; positivity
  have aux (k : ℕ) (hk : k ≤ n+1) (a c : ℝ) : |k * a * c| ≤ H * (a^2+c^2) := by
    rw [abs_mul,abs_mul,Nat.abs_cast,mul_assoc]
    refine mul_le_mul ?_ ?_ (by positivity) hp.le
    · unfold H
      exact_mod_cast hk
    · nlinarith only [sq_nonneg (|a|-|c|),sq_abs a,sq_abs c,sq_nonneg a,sq_nonneg c]
  rw [ray_identity A h,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_iff₀ hp |>.mpr
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (abs_add_le _ _).trans ((add_le_add (aux _ hj _ _) (aux _ hi _ _)).trans ?_)
  have hu : A.A (si i)^2 + B.A (si j)^2 + (A.A (co j)^2 + B.A (co i)^2) ≤
      (E A i + E A j + E B i + E B j) * 2 := by
    simp only [E_eq,co,si]
    nlinarith [sq_nonneg (A.A (line.waves.c (ray i))),sq_nonneg (A.A (line.waves.s (ray j))),
      sq_nonneg (B.A (line.waves.c (ray j))),sq_nonneg (B.A (line.waves.s (ray i)))]
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring)

end Face
end Torus
#print axioms Torus.Face.ray_identity
#print axioms Torus.Face.ray_bound
end ADM.LapseShell
