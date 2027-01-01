import TorusConeUpperQuadrature

/-! # Recover every circular coefficient from the two real quadratures -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

variable (b : Frame) (M : ScaleTT.Occ S → ℂ)

def orient (i : Mode S) : ℂ := if i.2 then -Complex.I else Complex.I

def pick (i : Mode S) := quad b i 0 + orient i • quad b i 1

theorem pick_eq (i j : Mode S) :
    pick b i j = if j = i then ((b.width i.1.val / b.unit : ℝ) : ℂ) else 0 := by
  obtain ⟨i,v⟩ := i
  obtain ⟨j,u⟩ := j
  by_cases h : j = i
  · subst j
    cases u <;> cases v <;> apply Complex.ext <;>
      simp [pick,orient,quad,Frame.metricDirection,unitCoord] <;> ring
  · cases v <;> cases u <;> apply Complex.ext <;>
      simp [pick,orient,quad,Frame.metricDirection,unitCoord,h]

theorem orient_norm (i : Mode S) : ‖orient i‖ = 1 := by
  unfold orient
  split <;> simp

theorem coupled_smul (a : ℂ) (x y z : Mode S → ℂ) :
    coupled M (a • x) y z = conj a * coupled M x y z := by
  simp only [coupled,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

private theorem pick_bound₁ (i : Mode S) (y z : Mode S → ℂ) {L : ℝ}
    (h : ∀ a, ‖coupled M (quad b i a) y z‖ ≤ L) :
    ‖coupled M (pick b i) y z‖ ≤ 2*L := by
  rw [pick,coupled₁,coupled_smul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,RCLike.norm_conj,orient_norm,one_mul,two_mul]
  exact add_le_add (h _) (h _)

private theorem pick_bound₂ (j : Mode S) (x z : Mode S → ℂ) {L : ℝ}
    (h : ∀ a, ‖coupled M x (quad b j a) z‖ ≤ L) :
    ‖coupled M x (pick b j) z‖ ≤ 2*L := by
  rw [coupled_swap]
  apply pick_bound₁
  intro a
  rw [coupled_swap]
  exact h a

theorem pick_bound (i j k : Mode S) {L : ℝ}
    (h : ∀ a d e, ‖coupled M (quad b i a) (quad b j d) (quad b k e)‖ ≤ L) :
    ‖coupled M (pick b i) (pick b j) (pick b k)‖ ≤ 8*L := by
  rw [show 8*L = 2*(2*(2*L)) by ring]
  apply pick_bound₁
  intro a
  apply pick_bound₂
  intro d
  rw [coupled_end]
  apply pick_bound₂
  intro e
  rw [coupled_end]
  exact h a d e

def distort (i : Mode S) := b.width i.1.val / b.unit

theorem distort_pos (i : Mode S) : 0 < distort b i := div_pos (b.pos _) b.positive

theorem pick_eval (i j k : Mode S) :
    coupled M (pick b i) (pick b j) (pick b k) =
      (distort b i : ℂ) * (distort b j : ℂ) * (distort b k : ℂ) *
        (weight (↑[i,j,k] : ScaleTT.Occ S) : ℂ) * M ↑[i,j,k] := by
  rw [coupled,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp [pick_eq,distort]
      · intro a _ ha
        simp [pick_eq,ha]
    · intro a _ ha
      simp [pick_eq,ha]
  · intro a _ ha
    simp [pick_eq,ha]

theorem weight_ge (μ : ScaleTT.Occ S) : 1 ≤ weight μ := by
  apply (sq_le_sq₀ zero_le_one (weight_pos _).le).mp
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ ih =>
    rw [ScaleTT.Triple.weight_cons_sq]
    exact ih.trans (le_mul_of_one_le_left (sq_nonneg _) (by simp))

theorem circular_bound (i j k : Mode S) {L : ℝ}
    (h : ∀ a d e, ‖coupled M (quad b i a) (quad b j d) (quad b k e)‖ ≤ L) :
    distort b i * distort b j * distort b k * ‖M ↑[i,j,k]‖ ≤ 8*L := by
  have hv := pick_bound b M i j k h
  rw [pick_eval] at hv
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (distort_pos _ _),
    abs_of_pos (weight_pos _)] at hv
  refine le_trans ?_ hv
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_pos (mul_pos (distort_pos _ _) (distort_pos _ _)) (distort_pos _ _)).le (weight_ge _))
    (norm_nonneg _)

#print axioms pick_eq
#print axioms circular_bound

end ADM.Quantum.TorusCone.Upper
