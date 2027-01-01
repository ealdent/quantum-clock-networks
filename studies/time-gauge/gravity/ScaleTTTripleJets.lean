import Bargmann
import ScaleTTTriplePolar

/-! # Contraction of pure creation jets and normalized vacuum matrix elements -/
noncomputable section
namespace ADM.Quantum.ScaleTT.Triple
open Bargmann
open scoped ContDiff ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℂ) {f : Phase ι → ℂ} {x : Phase ι} {r : ℝ}

private theorem sum_axes :
    ((0,z) : Phase ι) = ∑ i, ((z i).re • ((0,Pi.single i 1) : Phase ι) +
      (z i).im • ((0,Pi.single i Complex.I) : Phase ι)) := by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext i
    rw [Prod.snd_sum,Finset.sum_apply,Finset.sum_eq_single i]
    · simpa only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
        Pi.single_eq_same,Complex.real_smul,mul_one] using (Complex.re_add_im (z i)).symm
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp

private theorem expand_axis (b a d : ℂ) :
    (b.re:ℂ) * a + (b.im:ℂ) * d +
      Complex.I * (-(b.im:ℂ) * a + (b.re:ℂ) * d) =
      (2 * conj b) * ((a + Complex.I * d) / 2) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- The complex combination in the mode direction z probes only creation labels. -/
theorem dir_eq_sum (f : Phase ι → ℂ) (x : Phase ι) :
    dir (0,z) (0,Complex.I • z) f x =
      ∑ i, (2 * conj (z i)) * D (i,true) f x := by
  rw [dir,sum_axes z,sum_axes (Complex.I • z)]
  simp only [map_sum,map_add,map_smul,Complex.real_smul,Finset.mul_sum,
    ← Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_im,
    Complex.ofReal_neg]
  exact Finset.sum_congr rfl fun i _ => expand_axis (z i) _ _

/-- A finite jet can be taken through the contraction without differentiating
any infinite series or assuming a common neighborhood of infinite smoothness. -/
theorem jet_dir (w : List (Label ι)) (hf : ContDiffAt ℝ ∞ f x) :
    jet w (dir (0,z) (0,Complex.I • z) f) x =
      ∑ i, (2 * conj (z i)) * jet (w ++ [(i,true)]) f x := by
  have hD (i : ι) := D_smooth (i,true) hf
  have hc (i : ι) : ContDiffAt ℝ ∞ (fun y => (2 * conj (z i)) * D (i,true) f y) x :=
    contDiffAt_const.mul (hD i)
  rw [funext (dir_eq_sum z f)]
  simp only [jet_append,jet_cons,jet_nil]
  generalize (Finset.univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty =>
    have h₀ : ContDiffAt ℝ ∞ (fun _ : Phase ι => (0:ℂ)) x := contDiffAt_const
    simpa using jet_const_mul w 0 h₀
  | insert i T hi ih =>
    have hs : ContDiffAt ℝ ∞ (fun y => ∑ j ∈ T, (2 * conj (z j)) * D (j,true) f y) x :=
      ContDiffAt.sum fun j _ => hc j
    simp only [Finset.sum_insert hi]
    rw [jet_add w (hc i) hs,jet_const_mul w _ (hD i),ih]

theorem creation_jet_entry (w : List ι) (hf : ContDiffAt ℝ ∞ f (origin r)) :
    jet (w.map fun i => (i,true)) f (origin r) =
      (weight (↑w : Multiset ι) : ℂ) * entry f r ↑w 0 := by
  have hp : (↑w : Multiset ι).toList.Perm w := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList]
  have he : (labels (↑w : Multiset ι) 0).Perm (w.map fun i => (i,true)) := by
    simpa [labels] using hp.map (fun i => (i,true))
  rw [entry,jet_perm he hf,weight_zero,Complex.ofReal_one,mul_one,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos _).ne')]

/-- Ordered triples, allowing repeated modes. The weight restores the jet from
the normalized matrix, and no division by the permutation count is made. -/
def contraction (M : Multiset ι → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, conj (z i) * conj (z j) * conj (z k) *
    (weight (↑[i,j,k] : Multiset ι) : ℂ) * M ↑[i,j,k]

theorem dir_cube_eq_contraction (hf : ContDiffAt ℝ ∞ f (origin r)) :
    dir (0,z) (0,Complex.I • z)
      (dir (0,z) (0,Complex.I • z) (dir (0,z) (0,Complex.I • z) f)) (origin r) =
    8 * contraction z (fun μ => entry f r μ 0) := by
  have h₁ := dir_regular (0,z) (0,Complex.I • z) hf (m := ∞) (by simp)
  have h₂ := dir_regular (0,z) (0,Complex.I • z) h₁ (m := ∞) (by simp)
  rw [← jet_nil (dir _ _ _),jet_dir z [] h₂]
  simp only [jet_dir z _ h₁,jet_dir z _ hf,contraction,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have he : jet [(i,true),(j,true),(k,true)] f (origin r) =
      (weight (↑[i,j,k] : Multiset ι) : ℂ) * entry f r ↑[i,j,k] 0 :=
    creation_jet_entry [i,j,k] hf
  simp only [List.nil_append,List.cons_append,he]
  ring

#print axioms dir_eq_sum
#print axioms jet_dir
#print axioms creation_jet_entry
#print axioms dir_cube_eq_contraction
end ADM.Quantum.ScaleTT.Triple
