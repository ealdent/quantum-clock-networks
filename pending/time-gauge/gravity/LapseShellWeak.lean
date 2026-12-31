import LapseShellTorus

/-! # Volume and densitized inverse metric as weak test fields

Only their scalar pairings with smooth labels are needed. There is no
assumption of a smooth or even a continuous multiplier density.
-/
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

/-- A volume profile with a weak L² bound. For v this is
A(p) = ∫ v p and bound = ‖v‖₂. -/
structure Volume where
  A : R →ₗ[ℝ] ℝ
  bound : ℝ
  pos : 0 < A 1
  cs : ∀ p, (A p)^2 ≤ bound^2 * avg (p*p)

/- Volume Fourier bounds. -/
namespace Volume
variable (v : Volume)

theorem entry {p : R} {k : Index 3} (h : Study.Mode modes k p) : |v.A p| ≤ |v.bound| := by
  have hD : avg (p*p) ≤ 1 := by
    rcases h with rfl|rfl
    · change avg (cosine _ _ * cosine _ _) ≤ _
      rw [←phase_quarter]
      exact main_diagonal _ _
    · exact main_diagonal _ _
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  exact (v.cs p).trans (mul_le_of_le_one_right (sq_nonneg _) hD)

theorem bessel (s : Finset (Index 3)) (r : ℝ) :
    (∑ k ∈ s, (v.A (sine (wave k) r))^2) ≤ v.bound^2 := by
  classical
  let e k := sine (wave k) r
  let b k := v.A (e k)
  let p := ∑ k ∈ s, b k • e k
  have he (k) (hk : k ∈ s) : avg (e k*p) = b k * avg (e k*e k) := by
    simp only [p,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_eq_single_of_mem k hk ?_
    intro l _ hl
    rw [show avg (e k*e l) = 0 from ortho (Ne.symm hl) r,mul_zero]
  have ht : avg (p*p) ≤ ∑ k ∈ s, (b k)^2 := by
    conv_lhs => arg 2; lhs; unfold p
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [he k hk,←mul_assoc,←pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (main_diagonal _ _)
  have ha : v.A p = ∑ k ∈ s, (b k)^2 := by simp only [p,map_sum,map_smul,smul_eq_mul,pow_two,b]
  have hh := (v.cs p).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [ha,pow_two] at hh
  change (∑ k ∈ s, (b k)^2) ≤ _
  by_cases hi : 0 < ∑ k ∈ s, (b k)^2
  · exact le_of_mul_le_mul_right hh hi
  · exact (le_of_not_gt hi).trans (sq_nonneg _)

theorem modes_bound (s : Finset (Index 3)) :
    (∑ k ∈ s, ((v.A (modes.c k))^2+(v.A (modes.s k))^2)) ≤ 2*v.bound^2 := by
  rw [Finset.sum_add_distrib,two_mul]
  refine add_le_add ?_ (v.bessel s 0)
  change ∑ k ∈ s, (v.A (cosine (wave k) 0))^2 ≤ _
  simp_rw [←phase_quarter]
  exact v.bessel s _

end Volume

/-- J_ij(p) is the action of v q^{ij} on p. A uniform L¹ bound on
the nine components suffices. No derivative of q occurs. -/
structure Flux where
  J : I → I → R →ₗ[ℝ] ℝ
  bound : ℝ
  le : ∀ i j p (B : ℝ), (∀ x, |eval x p| ≤ B) → |J i j p| ≤ |bound| * B

namespace Flux
variable (m : Flux)

/-- Lie variation of a volume reading under X = q⁻¹ dN. -/
def change (N p : R) := -(∑ i, ∑ j, m.J i j (chart.d i p * chart.d j N))

theorem change_bound {p N : R} {k : Index 3} {i : Fin 3}
    (hn : N = modes.C i ∨ N = modes.S₁ i) (hp : Study.Mode modes k p) :
    |m.change N p| ≤ 9 * |m.bound| * height k := by
  rw [change,abs_neg]
  have ht (i j : I) :
      |m.J i j (chart.d i p * chart.d j N)| ≤ |m.bound| * height k := by
    apply m.le
    intro x
    rw [map_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (lapse_grad hn j x)).trans (mode_grad hp i x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : I, ∑ _ : I, |m.bound| * height k) ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ht i j)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,I]
    norm_num
    linarith

def skew (v : Volume) (N p q : R) :=
  (v.A p * m.change N q - m.change N p * v.A q)/2

theorem skew_bound (v : Volume) {k : Index 3} {i : Fin 3} {N p q : R}
    (hn : N = modes.C i ∨ N = modes.S₁ i) (hp : Study.Mode modes (next k i) p)
    (hq : Study.Mode modes k q) :
    |m.skew v N p q| ≤ 18 * |m.bound| * |v.bound| * height k := by
  have ht := height_one k
  have hp' := m.change_bound hn hp
  rw [height_next] at hp'
  have hu := mul_le_mul_of_nonneg_left
    (show height k + 1 ≤ 2 * height k by linarith) (show 0 ≤ 9*|m.bound| by positivity)
  have hl := mul_le_mul (v.entry hp) (m.change_bound hn hq) (abs_nonneg _) (abs_nonneg _)
  have hr := mul_le_mul (hp'.trans hu) (v.entry hq) (abs_nonneg _) (by positivity)
  rw [skew,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hv := mul_nonneg (mul_nonneg (abs_nonneg m.bound) (abs_nonneg v.bound)) (height_pos k).le
  linarith only [hl,hr,hv]

end Flux
end Torus
#print axioms Torus.Volume.modes_bound
#print axioms Torus.Flux.skew_bound
end ADM.LapseShell
