import SplitThreeSupportVacuum

/-! # Cancellation of the sixth coefficients from the antisymmetric inner bracket -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

attribute [local irreducible] H6 K8

private theorem smear_left (f : R) (O : Cell n → End) (Y : End) :
    Repeat.act (smear n f O) Y = (count n:ℂ)⁻¹ •
      ∑ x, (TorusSpace.eval (node n x) f:ℂ) • Repeat.act (O x) Y := by
  rw [act_flip,smear,map_smul,map_sum]
  simp only [map_smul]
  simp only [act_flip Y,smul_neg,Finset.sum_neg_distrib,neg_neg]

private theorem diagonal (hn : 20 ≤ n) (h : R) {x y : Cell n} (hxy : x ≠ y) :
    vacuum (Repeat.act (smear n h K8) (Repeat.act (K8 x) (H6 y))) = 0 := by
  rw [smear_left]
  simp only [map_smul,map_sum,six_off hn hxy,smul_zero,sum_const_zero]

private theorem symmetric (L : End →ₗ[ℂ] ℂ)
    (h : ∀ x y : Cell n, x ≠ y → L (Repeat.act (K8 x) (H6 y)) = 0) (f g : R) :
    L (Repeat.act (smear n f K8) (smear n g H6)) =
      L (Repeat.act (smear n g K8) (smear n f H6)) := by
  rw [smear_left,smear_left]
  simp only [smear,map_sum,map_smul]
  congr 1
  apply sum_congr rfl
  intro x _
  have hd (u : R) :
      (∑ y, (TorusSpace.eval (node n y) u:ℂ) • L (Repeat.act (K8 x) (H6 y))) =
        (TorusSpace.eval (node n x) u:ℂ) • L (Repeat.act (K8 x) (H6 x)) := by
    rw [sum_eq_single_of_mem x (mem_univ x)]
    intro y _ hy
    rw [h x y hy.symm,smul_zero]
  rw [hd g,hd f]
  simp only [smul_eq_mul]
  ring

/-- The two terms with the sixth coefficient inside the antisymmetrization
cancel on every grid of the ADM cutoff sequence. -/
theorem six_cancel (hn : 20 ≤ n) (h f g : R) :
    vacuum (Repeat.act (smear n h K8)
      (Repeat.act (smear n f K8) (smear n g H6) -
       Repeat.act (smear n g K8) (smear n f H6))) = 0 := by
  rw [map_sub,map_sub,sub_eq_zero]
  exact symmetric (n:=n) (vacuum.comp (Repeat.act (smear n h K8))) (fun _ _ hxy =>
    diagonal hn h hxy) f g

#print axioms six_cancel
end ADM.Split.Three
