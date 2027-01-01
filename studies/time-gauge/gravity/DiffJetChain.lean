import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Jet congruences and the derivative gain for multivariate composition -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {m n k : ℕ} {x : E} {f f' : E → F} {g g' : F → G}

/-- Equality of full Fréchet jets through order k, including values. -/
def Same (k : ℕ) (x : E) (f f' : E → F) : Prop :=
  ∀ i : ℕ, i ≤ k → iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i f' x

theorem Same.refl (k : ℕ) (x : E) (f : E → F) : Same k x f f := fun _ _ => rfl

theorem Same.symm (h : Same k x f f') : Same k x f' f := fun i hi => (h i hi).symm

theorem Same.trans {f'' : E → F} (h : Same k x f f') (h' : Same k x f' f'') :
    Same k x f f'' := fun i hi => (h i hi).trans (h' i hi)

theorem Same.lower (h : Same k x f f') (hm : m ≤ k) : Same m x f f' :=
  fun i hi => h i (hi.trans hm)

theorem Same.value (h : Same k x f f') : f x = f' x :=
  congrArg (fun p => p (fun _ => (0:E))) (h 0 (Nat.zero_le _))

theorem Same.local_eq (h : f =ᶠ[𝓝 x] f') (k : ℕ) : Same k x f f' :=
  fun i _ => (h.iteratedFDeriv ℝ i).eq_of_nhds

/-- The size of any one block plus the number of other blocks is at most n. -/
theorem block_bound (c : OrderedFinpartition n) (i : Fin c.length) :
    c.partSize i + c.length ≤ n+1 := by
  have e : ∑ j, c.partSize j = n := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  have lo : ∑ j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, c.partSize j :=
    sum_le_sum (fun j _ => c.partSize_pos j)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at lo
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  omega

/-- One summand in the multilinear chain rule. -/
def term (x : E) (g : F → G) (f : E → F) (c : OrderedFinpartition n) : E [×n]→L[ℝ] G :=
  c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x)

theorem chain (hg : ContDiffAt ℝ m g (f x)) (hf : ContDiffAt ℝ m f x) (hn : n ≤ m) :
    iteratedFDeriv ℝ n (g ∘ f) x = ∑ c : OrderedFinpartition n, term x g f c :=
  iteratedFDeriv_comp hg hf (by exact_mod_cast hn)

theorem term_congr (c : OrderedFinpartition n)
    (hg : iteratedFDeriv ℝ c.length g (f x) = iteratedFDeriv ℝ c.length g' (f' x))
    (hf : ∀ i, iteratedFDeriv ℝ (c.partSize i) f x = iteratedFDeriv ℝ (c.partSize i) f' x) :
    term x g f c = term x g' f' c := by
  unfold term
  rw [hg,funext hf]

theorem Same.comp (hg : Same k (f x) g g') (hf : Same k x f f')
    (a : ContDiffAt ℝ k g (f x)) (b : ContDiffAt ℝ k f x)
    (a' : ContDiffAt ℝ k g' (f' x)) (b' : ContDiffAt ℝ k f' x) :
    Same k x (g ∘ f) (g' ∘ f') := by
  intro i hi
  rw [chain a b hi,chain a' b' hi]
  apply sum_congr rfl
  intro c _
  apply term_congr c
  · rw [hg c.length (c.length_le.trans hi),hf.value]
  · exact fun j => hf _ ((c.partSize_le j).trans hi)

/-- Inner derivatives above k can appear at order at most 2k only if
the outer jet uses at most k arguments. The two outer jets then cancel. -/
theorem gain (hg : Same k (f x) g g') (hf : Same k x f f')
    (a : ContDiffAt ℝ n g (f x)) (a' : ContDiffAt ℝ n g' (f x))
    (b : ContDiffAt ℝ n f x) (b' : ContDiffAt ℝ n f' x) (hn : n ≤ 2*k) :
    iteratedFDeriv ℝ n (g ∘ f) x - iteratedFDeriv ℝ n (g' ∘ f) x =
    iteratedFDeriv ℝ n (g ∘ f') x - iteratedFDeriv ℝ n (g' ∘ f') x := by
  have a₁ : ContDiffAt ℝ n g (f' x) := hf.value ▸ a
  have a₂ : ContDiffAt ℝ n g' (f' x) := hf.value ▸ a'
  rw [chain a b le_rfl,chain a' b le_rfl,chain a₁ b' le_rfl,chain a₂ b' le_rfl,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  by_cases hc : c.length ≤ k
  · have eq := hg c.length hc
    rw [term_congr c eq (fun _ => rfl),sub_self]
    rw [hf.value] at eq
    rw [term_congr c eq (fun _ => rfl),sub_self]
  · have hj (i : Fin c.length) : c.partSize i ≤ k := by
      have he := block_bound c i
      omega
    exact congrArg₂ (· - ·)
      (term_congr c (congrArg (iteratedFDeriv ℝ c.length g) hf.value) (fun i => hf _ (hj i)))
      (term_congr c (congrArg (iteratedFDeriv ℝ c.length g') hf.value) (fun i => hf _ (hj i)))

#print axioms block_bound
#print axioms Same.comp
#print axioms gain
end ADM.DiffJet
