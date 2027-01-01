import SplitBlockSupport

/-! # Deleting a pair of slots gives the formal Poisson bracket -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

def per (l : List ι) (f : ι → List ι → Block ι) : Block ι :=
  Block.collect (univ : Finset (Fin (cuts l).length)) fun i =>
    f ((cuts l).get i).1 ((cuts l).get i).2

theorem slots_index {V : Type} [AddCommGroup V] (l : List ι) (f : ι → List ι → V) :
    slots l f = ∑ i : Fin (cuts l).length, f ((cuts l).get i).1 ((cuts l).get i).2 := by
  unfold slots
  let h (z : ι × List ι) := f z.1 z.2
  rw [← List.sum_ofFn]
  change _ = (List.ofFn (h ∘ (cuts l).get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

theorem eval_per (l : List ι) (f : ι → List ι → Block ι) (x : ι → ℝ) :
    (per l f).eval x = slots l fun a r => (f a r).eval x := by
  rw [per,Block.eval_collect,slots_index]

theorem wick_per (l : List ι) (f : ι → List ι → Block ι) (F : Family ι A) :
    (per l f).wick F = slots l fun a r => (f a r).wick F := by
  rw [per,Block.wick_collect,slots_index]

theorem deg_per (l : List ι) (f : ι → List ι → Block ι) {d : ℕ}
    (h : ∀ a r, (a,r) ∈ cuts l → (f a r).Degree d) : (per l f).Degree d :=
  Block.deg_collect _ fun i _ => h _ _ ((cuts l).get_mem i)

theorem on_per (l : List ι) (f : ι → List ι → Block ι) {R : List ι → Prop}
    (h : ∀ a r, (a,r) ∈ cuts l → (f a r).On R) : (per l f).On R :=
  Block.on_collect _ fun i _ => h _ _ ((cuts l).get_mem i)

def reduce (σ : ι → ι → ℝ) (l m : List ι) :=
  per l fun a r => per m fun b s => Block.atom (σ a b) (r++s)

def bracket (σ : ι → ι → ℝ) (P Q : Block ι) :=
  Block.collect P.terms fun i => Block.collect Q.terms fun j =>
    (reduce σ (P.w i) (Q.w j)).scale (P.c i * Q.c j)

theorem deg_bracket (σ : ι → ι → ℝ) {P Q : Block ι} {d e : ℕ}
    (hp : P.Degree d) (hq : Q.Degree e) : (bracket σ P Q).Degree (d+e-2) := by
  apply Block.deg_collect
  intro i hi
  apply Block.deg_collect
  intro j hj
  apply Block.Degree.scale
  apply deg_per
  intro a r hr
  apply deg_per
  intro b t ht
  apply Block.deg_atom
  rw [List.length_append]
  have := hp i hi
  have := hq j hj
  have := (cut_info hr).2.1
  have := (cut_info ht).2.1
  omega

def CCR (σ : ι → ι → ℝ) (F : Family ι A) := ∀ a b,
  F.C a b - F.C b a = Complex.I * (σ a b : ℂ)

theorem wick_reduce {σ : ι → ι → ℝ} {F : Family ι A} (h : CCR σ F) (l m : List ι) :
    Complex.I • (reduce σ l m).wick F = F.single l m := by
  unfold CCR at h
  simp only [reduce,wick_per,Block.wick_atom,Family.single,h,mul_smul,slots_smul]

#print axioms slots_index
#print axioms eval_per
#print axioms wick_per
#print axioms deg_per
#print axioms on_per
#print axioms deg_bracket
#print axioms wick_reduce

end ADM.Split
