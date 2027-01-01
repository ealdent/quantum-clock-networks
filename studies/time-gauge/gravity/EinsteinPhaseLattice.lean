import EinsteinPhaseStep

/-! # Paired boxes inside the open Einstein cone

At scale Dn each of six lattice indices ranges over n values. The first
momentum has third coordinate n + 2i + j, so either j = 0 or j = 1
can be chosen separately for every index without identifying two pairs.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell.Phase
open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Forward)
set_option maxHeartbeats 850000

private def paired {n : ℕ} (a : I → Fin n) (j : Fin 2) : I → Fin (3*n) :=
  fun i => ⟨if i = 2 then n + 2 * (a i).val + j.val else (a i).val, by
    have := (a i).isLt
    split <;> omega⟩

def left (D : ℕ) {n : ℕ} (z : Grid n) (j : Fin 2) :=
  perturb (D*n) (k₁ 1) (paired z.1 j)

def right (D : ℕ) {n : ℕ} (z : Grid n) := perturb (D*n) (k₂ 1) z.2

theorem recover {D n : ℕ} {x y : Grid n} {i j : Fin 2}
    (ha : left D x i = left D y j) (hb : right D x = right D y) : x = y := by
  have eq := perturb_injective (D*n) (k₁ 1) (3*n) ha
  refine Prod.ext ?_ (perturb_injective (D*n) (k₂ 1) n hb)
  funext k
  apply Fin.ext
  have e := congrArg Fin.val (congrFun eq k)
  simp only [paired] at e
  split at e <;> omega

theorem forward {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (z : Grid n) (j : Fin 2) :
    Forward (left D z j) ∧ Forward (right D z) ∧ Forward (left D z j + right D z) := by
  have h : 0 < (↑(D*n):ℤ) := Int.natCast_pos.mpr (Nat.mul_pos hD hn)
  constructor
  · left
    simp [left,perturb,k₁]
    omega
  constructor
  · norm_num [Forward,right,perturb,k₂]
    omega
  · left
    simp [left,right,perturb,k₁,k₂]
    omega

private theorem offset_bound {D n K : ℕ} {ε : ℝ} (hD : 0 < D) (hn : 0 < n)
    (hε : 3 < D * ε) (hK : K ≤ 3*n) (p : LatticeTT.Lattice) (a : I → Fin K) (i : I) :
    |((D:ℝ)*n)⁻¹ * (perturb (D*n) p a i : ℝ) - (p i : ℝ)| < ε := by
  have hp : 0 < (D:ℝ)*n := by positivity
  have eq : ((D:ℝ)*n)⁻¹ * (perturb (D*n) p a i : ℝ) - (p i : ℝ) =
      ((a i).val:ℝ) / (D*n) := by
    simp only [perturb,Int.cast_add,Int.cast_natCast,Int.cast_mul,Nat.cast_mul]
    field_simp
    ring
  rw [eq,abs_of_nonneg (by positivity),div_lt_iff₀ hp]
  have hi : ((a i).val:ℝ) < 3*n := by exact_mod_cast (a i).isLt.trans_le hK
  exact hi.trans (by linarith only [mul_lt_mul_of_pos_right hε (Nat.cast_pos.mpr hn)])

theorem boxes (M : ℝ) :
    ∃ D : ℕ, 0 < D ∧ M < D ∧ ∀ n : ℕ, 0 < n → ∀ (z : Grid n) (j : Fin 2),
      Near ((D:ℝ)*n)⁻¹ (left D z j) (right D z) := by
  obtain ⟨ε,he,h⟩ := neighborhood
  obtain ⟨D,hD⟩ := exists_nat_gt (max (3/ε) M)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hD
  have hd : 0 < D := Nat.cast_pos.mp (lt_trans (by positivity) h₁)
  have hε := (div_lt_iff₀ he).mp h₁
  refine ⟨D,hd,h₂,fun n hn z j => ?_⟩
  exact h _ _ _ (by positivity) (offset_bound hd hn hε le_rfl _ (paired z.1 j))
    (offset_bound hd hn hε (by omega) _ z.2)

theorem paired_step {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (z : Grid n)
    (h : ∀ j : Fin 2, Near ((D:ℝ)*n)⁻¹ (left D z j) (right D z)) :
    total (left D z 1) (right D z) - total (left D z 0) (right D z) ∈
      Set.Icc (1/(3*(D:ℝ))) (4/(D:ℝ)) := by
  refine step_band (Nat.cast_pos.mpr hD) hn rfl rfl ?_ ?_ ?_ ?_ (h 0) (h 1)
  all_goals
    norm_num [left,right,perturb,paired,show k₁ 1 2 = 0 from rfl,show k₂ 1 2 = 0 from rfl] <;>
      omega

#print axioms recover
#print axioms boxes
#print axioms paired_step

end ADM.Quantum.HJ.TensorCubic.Shell.Phase
