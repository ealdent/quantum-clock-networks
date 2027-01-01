import SplitCostNeighborhood

/-! # Absolute coefficient mass, word length and support radius under stencil operations -/
noncomputable section
namespace ADM.Split.Cost
open TorusSpace SplitLimit SplitADM Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι κ : Type}

/-- Count all terms of the literal expansion before collecting like words. -/
def mass (P : Block ι) : ℝ := ∑ i ∈ P.terms, |P.c i|

theorem mass_nonneg (P : Block ι) : 0 ≤ mass P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem mass_atom (c : ℝ) (l : List ι) : mass (Block.atom c l) = |c| := by
  simp [mass,Block.atom]

@[simp] theorem mass_scale (P : Block ι) (c : ℝ) : mass (P.scale c) = |c| * mass P := by
  simp only [mass,Block.scale,abs_mul,Finset.mul_sum]

@[simp] theorem mass_plus (P Q : Block ι) : mass (P.plus Q) = mass P + mass Q := by
  simp [mass,Block.plus,Finset.sum_disjSum]

@[simp] theorem mass_prod (P Q : Block ι) : mass (P.prod Q) = mass P * mass Q := by
  simp only [mass,Block.prod,Finset.sum_product,abs_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

@[simp] theorem mass_collect {α : Type} (S : Finset α) (f : α → Block ι) :
    mass (Block.collect S f) = ∑ i ∈ S, mass (f i) := by
  simp only [mass,Block.collect,Finset.sum_sigma]

/-- The powers of N track differences multiplied in a single term.
The bound on degree includes even syntactic terms with zero coefficient. -/
structure Estimate (e : Form κ) (d w r : ℕ) : Prop where
  growth : ∃ C : ℝ, 0 < C ∧ ∀ n (s : Site n), mass (expand n e s) ≤ C * ((n+1:ℕ):ℝ)^w
  degree : ∀ n (s : Site n), (expand n e s).Degree d
  support : ∀ n (s : Site n), (expand n e s).On (fun l => ∀ a ∈ l, Within r s a.1)

namespace Estimate
variable {p q : Form κ} {d e w u r : ℕ}

theorem add (hp : Estimate p d w r) (hq : Estimate q d w r) :
    Estimate (.add p q) d w r := by
  refine ⟨?_,?_,fun n s => (hp.support n s).plus (hq.support n s)⟩
  · obtain ⟨A,hA,ha⟩ := hp.growth
    obtain ⟨B,hB,hb⟩ := hq.growth
    refine ⟨A+B,add_pos hA hB,fun n s => ?_⟩
    rw [expand,mass_plus,add_mul]
    exact add_le_add (ha n s) (hb n s)
  intro n s
  simpa only [max_self] using (hp.degree n s).plus (hq.degree n s)

theorem sub (hp : Estimate p d w r) (hq : Estimate q d w r) :
    Estimate (.sub p q) d w r := by
  refine ⟨?_,?_,fun n s => (hp.support n s).plus ((hq.support n s).scale _)⟩
  · obtain ⟨A,hA,ha⟩ := hp.growth
    obtain ⟨B,hB,hb⟩ := hq.growth
    refine ⟨A+B,add_pos hA hB,fun n s => ?_⟩
    rw [expand,mass_plus,mass_scale,abs_neg,abs_one,one_mul,add_mul]
    exact add_le_add (ha n s) (hb n s)
  intro n s
  simpa only [max_self] using (hp.degree n s).plus ((hq.degree n s).scale (-1))

theorem mul (hp : Estimate p d w r) (hq : Estimate q e u r) :
    Estimate (.mul p q) (d+e) (w+u) r := by
  refine ⟨?_,fun n s => (hp.degree n s).prod (hq.degree n s),?_⟩
  · obtain ⟨A,hA,ha⟩ := hp.growth
    obtain ⟨B,hB,hb⟩ := hq.growth
    refine ⟨A*B,mul_pos hA hB,fun n s => ?_⟩
    rw [expand,mass_prod,pow_add,mul_mul_mul_comm A B]
    exact mul_le_mul (ha n s) (hb n s) (mass_nonneg _) (by positivity)
  intro n s
  exact (hp.support n s).prod (hq.support n s) fun _ _ hl hm a ha =>
    (List.mem_append.mp ha).elim (hl a) (hm a)

theorem zero (κ : Type) (d w r : ℕ) : Estimate (.coeff 0 : Form κ) d w r := by
  refine ⟨⟨1,zero_lt_one,?_⟩,fun _ _ => Block.deg_atom _ (Nat.zero_le _),
    fun _ _ => Block.on_atom _ (by simp)⟩
  intro n s
  rw [expand,mass_atom,sample,map_zero,abs_zero]
  positivity

theorem field (j : κ × Bool) (r : ℕ) : Estimate (.field j) 1 0 r := by
  refine ⟨⟨1,zero_lt_one,by intros; simp [expand]⟩,
    fun _ _ => Block.deg_atom _ le_rfl,?_⟩
  intro n s
  exact Block.on_atom _ (by simpa only [List.forall_mem_singleton] using Within.refl r s)

theorem coeff (κ : Type) (a : ℝ) (r : ℕ) :
    Estimate (.coeff (algebraMap ℝ R a) : Form κ) 0 0 r := by
  refine ⟨⟨|a|+1,by positivity,?_⟩,fun _ _ => Block.deg_atom _ le_rfl,
    fun _ _ => Block.on_atom _ (by simp)⟩
  intro n s
  rw [expand,mass_atom,sample,AlgHom.commutes,pow_zero,mul_one]
  change |a| ≤ |a| + 1
  linarith

theorem half_left (hp : Estimate p d w r) :
    Estimate (.mul (.coeff (half R)) p) d w r := by
  simpa only [Nat.zero_add] using (coeff κ (1/2) r).mul hp

theorem total {α : Type} [Fintype α] {f : α → Form κ} (h : ∀ a, Estimate (f a) d w r) :
    Estimate (.total f) d w r := by
  unfold Expr.total
  induction (univ : Finset α).toList with
  | nil => exact zero _ _ _ _
  | cons i l ih => exact (h i).add ih

theorem pair {A B : Tensor E} (ha : ∀ i j, Estimate (A i j) d w r)
    (hb : ∀ i j, Estimate (B i j) e u r) :
    Estimate (pairE A B) (d+e) (w+u) r :=
  total fun i => total fun j => (ha i j).mul (hb i j)

end Estimate

#print axioms mass_nonneg
#print axioms mass_atom
#print axioms mass_scale
#print axioms mass_plus
#print axioms mass_prod
#print axioms mass_collect
#print axioms Estimate.add
#print axioms Estimate.sub
#print axioms Estimate.mul
#print axioms Estimate.zero
#print axioms Estimate.field
#print axioms Estimate.coeff
#print axioms Estimate.half_left
#print axioms Estimate.total
#print axioms Estimate.pair
end ADM.Split.Cost
