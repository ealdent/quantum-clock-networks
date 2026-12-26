import Formal.ClockInterveneShape
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! If the number of outside levels is smaller than m, the m consecutive powers of their phases obey one common linear dependence for every amplitude. Center its largest coefficient at the peak. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable [Fintype B]

theorem dependence (z : B → ℂ) (h : Fintype.card B < m) :
    ∃ (a : Fin m → ℂ) (j : Fin m), 0 < ‖a j‖ ∧ (∀ i, ‖a i‖ ≤ ‖a j‖) ∧
      ∀ (c : B → ℂ) (n : ℕ), (∑ i, a i * signal z c univ (n+i.val)) = 0 := by
  let f (i : Fin m) (b : B) := z b ^ i.val
  have d : ¬ LinearIndependent ℂ f := by
    intro u
    have k := u.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at k
    exact (not_le.mpr h) k
  obtain ⟨a,e,l,g⟩ := Fintype.not_linearIndependent_iff.mp d
  obtain ⟨j,_,w⟩ := exists_max_image univ (fun i => ‖a i‖) ⟨l,mem_univ l⟩
  refine ⟨a,j,(norm_pos_iff.mpr g).trans_le (w l (mem_univ _)),
    fun i => w i (mem_univ _),?_⟩
  intro c n
  simp only [signal,mul_sum,pow_add]
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have p := congrFun e b
  simp only [sum_apply,Pi.smul_apply,f,smul_eq_mul,Pi.zero_apply] at p
  calc
    _ = c b * z b ^ n * ∑ i, a i * z b ^ i.val := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [p,mul_zero]

theorem without {I : Type} (u : Fin m → ℂ) (b : I → Fin m → ℂ)
    (h : ∀ v, ∑ i, u i * b v i = 0) (j : Fin m) (v : I) :
    ‖u j‖^2 * ‖b v j‖^2 ≤ ((m-1:ℕ):ℝ) *
      ∑ i ∈ univ.erase j, ‖u i‖^2 * ‖b v i‖^2 := by
  let g (i : Fin m) := u i * b v i
  have e : ∑ i ∈ univ.erase j, g i = -g j := by
    rw [sum_erase_eq_sub (mem_univ j),show ∑ i, g i = 0 from h v,zero_sub]
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (univ.erase j) g) 2
  rw [e,norm_neg] at a
  have r := sum_mul_sq_le_sq_mul_sq (univ.erase j) (fun _ => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at r
  simpa only [g,norm_mul,mul_pow] using a.trans r

theorem centered_bound {I : Type} [Fintype I] (z : B → ℂ) (c : I → B → ℂ)
    (k : Fintype.card B < m) {p : ℕ → ℝ}
    (g : ∀ n, p n = ∑ v, ‖signal z (c v) univ n‖^2)
    {δ : ℝ} (h : ∀ n, 0 < n → n < 2*m → n ≠ m → p n ≤ δ) :
    p m ≤ ((m-1:ℕ):ℝ)^2 * δ := by
  obtain ⟨a,j,u,v,w⟩ := dependence z k
  let n := m - j.val
  let b (x : I) (i : Fin m) := signal z (c x) univ (n+i.val)
  have t : ∀ x, ∑ i, a i * b x i = 0 := fun x => w (c x) n
  have d (i : Fin m) : ∑ x, ‖b x i‖^2 = p (n+i.val) := (g _).symm
  have h₀ : 0 ≤ ‖a j‖ ^ 2 := sq_nonneg _
  let l : ℝ := ((m-1:ℕ):ℝ)
  have y (i : Fin m) (e : i ∈ univ.erase j) :
      ‖a i‖^2 * p (n+i.val) ≤ ‖a j‖^2 * δ := by
    have b₀ : 0 ≤ p (n+i.val) := (d i).symm ▸ (sum_nonneg fun _ _ => sq_nonneg _)
    have ne : i.val ≠ j.val := fun m => (mem_erase.mp e).1 (Fin.ext m)
    apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (v i) _) _ b₀ h₀
    exact h _ (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
  apply le_of_mul_le_mul_left _ (show 0 < ‖a j‖^2 by positivity)
  calc
    _ = ∑ x, ‖a j‖^2 * ‖b x j‖^2 := by
      rw [← mul_sum,d,show n+j.val = m by unfold n; omega]
    _ ≤ ∑ x, l*(∑ i ∈ univ.erase j, ‖a i‖^2 * ‖b x i‖^2) :=
      sum_le_sum fun x _ => without a b t j x
    _ = l * (∑ i ∈ univ.erase j, ‖a i‖^2 * p (n+i.val)) := by
      rw [← mul_sum,sum_comm]
      simp only [← mul_sum,d]
    _ ≤ l * (∑ _ ∈ univ.erase j, ‖a j‖^2 * δ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum y) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,nsmul_eq_mul,l]
      ring

end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
