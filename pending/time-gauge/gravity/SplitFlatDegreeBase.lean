import SplitCost
import SplitRepeatLine
import SplitSemiWick

/-! # Homogeneous blocks in an affine change of the field variables -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {ι κ A : Type} {n k K : ℕ} {P : Block ι}

/-- Retain a field letter at the front of each word. -/
def prefixBlock (a : ι) (P : Block ι) : Block ι :=
  { P with w := fun i => a :: P.w i }

/-- Split each letter into a fixed scalar and a multiple of a field.
Multiplicity is kept even for identical letters. -/
def affineWord (z : ι → ℝ) (d : ℝ) : List ι → Block ι
  | [] => Block.atom 1 []
  | a :: l =>
    let B := affineWord z d l
    (B.scale (z a)).plus ((prefixBlock a B).scale d)

def affineBlock (z : ι → ℝ) (d : ℝ) (P : Block ι) : Block ι :=
  Block.collect P.terms fun i => (affineWord z d (P.w i)).scale (P.c i)

def ofLength (k : ℕ) (P : Block ι) : Block ι :=
  { P with terms := P.terms.filter fun i => (P.w i).length = k }

/-- Component homogeneous of degree k in the fluctuations around z. -/
def degree (z : ι → ℝ) (k : ℕ) (P : Block ι) : Block ι :=
  ofLength k (affineBlock z 1 P)

theorem on_degree (h : P.Degree K) : P.On (fun l => l.length ≤ K) :=
  fun i hi _ => h i hi

theorem degree_length (z : ι → ℝ) (k : ℕ) (P : Block ι) :
    (degree z k P).On (fun l => l.length = k) :=
  fun _ hi _ => (mem_filter.mp hi).2

private theorem word_sublist (z : ι → ℝ) (d : ℝ) (l : List ι) :
    (affineWord z d l).On (fun m => m.Sublist l) := by
  induction l with
  | nil => exact Block.on_atom _ (List.Sublist.refl _)
  | cons a l ih =>
    apply Block.On.plus
    · exact Block.On.scale _ (ih.mono fun _ h => h.cons a)
    apply Block.On.scale
    intro i hi hc
    exact (ih i hi hc).cons₂ a

theorem affine_on {R : List ι → Prop} (h : P.On R)
    (sub : ∀ l m : List ι, m.Sublist l → R l → R m) (z : ι → ℝ) (d : ℝ) :
    (affineBlock z d P).On R := by
  apply Block.on_collect
  intro i hi
  by_cases hc : P.c i = 0
  · intro j _ hj
    exact (hj (by simp [Block.scale,hc])).elim
  exact Block.On.scale _ ((word_sublist z d (P.w i)).mono fun _ hm => sub _ _ hm (h i hi hc))

theorem degree_on {R : List ι → Prop} (h : P.On R)
    (sub : ∀ l m : List ι, m.Sublist l → R l → R m) (z : ι → ℝ) (k : ℕ) :
    (degree z k P).On R := by
  intro i hi hc
  exact affine_on h sub z 1 i (mem_filter.mp hi).1 hc

theorem degree_local {s : Site n} {P : Chart n κ} (h : P.On (Cost.localWords s))
    (z : Config n κ) (k : ℕ) : (degree z k P).On (Cost.localWords s) :=
  degree_on h (fun _ _ hm hl a ha => hl a (hm.subset ha)) z k

private theorem mass_word (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1) (l : List ι) :
    Cost.mass (affineWord z 1 l) ≤ 2 ^ l.length := by
  induction l with
  | nil => simp [affineWord]
  | cons a l ih =>
    rw [affineWord,Cost.mass_plus,Cost.mass_scale,Cost.mass_scale,abs_one,one_mul]
    change |z a| * Cost.mass (affineWord z 1 l) + Cost.mass (affineWord z 1 l) ≤ _
    nth_rw 2 [←one_mul (Cost.mass (affineWord z 1 l))]
    rw [←add_mul,List.length_cons,pow_succ']
    exact mul_le_mul (by linarith [hz a]) ih (Cost.mass_nonneg _) (by norm_num)

theorem affine_mass (h : P.On (fun l => l.length ≤ K)) (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    Cost.mass (affineBlock z 1 P) ≤ 2^K * Cost.mass P := by
  rw [affineBlock,Cost.mass_collect,show Cost.mass P = ∑ i ∈ P.terms, |P.c i| from rfl,
    Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Cost.mass_scale,mul_comm]
  by_cases hc : P.c i = 0
  · simp [hc]
  exact mul_le_mul_of_nonneg_right ((mass_word z hz _).trans
    (pow_le_pow_right₀ (by norm_num) (h i hi hc))) (abs_nonneg _)

theorem degree_mass (h : P.On (fun l => l.length ≤ K)) (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (k : ℕ) : Cost.mass (degree z k P) ≤ 2^K * Cost.mass P := by
  refine le_trans ?_ (affine_mass h z hz)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

#print axioms prefixBlock
#print axioms affineWord
#print axioms affineBlock
#print axioms ofLength
#print axioms degree
#print axioms on_degree
#print axioms degree_length
#print axioms affine_on
#print axioms degree_on
#print axioms degree_local
#print axioms affine_mass
#print axioms degree_mass
end ADM.Split.FlatPair
