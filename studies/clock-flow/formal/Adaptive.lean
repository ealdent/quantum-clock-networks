import ClockFlow.TreeNorm

/-! A single local instrument must supply all its Kraus operators
at once. The settings may be functions of the whole prior transcript. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G ζ : Type*} {ι : ℕ → Type*} {n : ℕ}
    {A B : ∀ n, ι n → G → ζ → G} {L : ℕ → ℕ → Set (G → ζ → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G} {a : ℕ → ℕ}

abbrev Leaf (ζ : Type*) (n : ℕ) := Fin n → ζ

def walk (B : ∀ n, ι n → G → ζ → G) (p : ∀ n, Leaf ζ n → ι n)
    (x : G) : ∀ n, Leaf ζ n → G
  | 0, _ => x
  | n+1, d => B n (p n (Fin.tail d)) (walk B p x n (Fin.tail d)) (d 0)

theorem walk_more (B : ∀ n, ι n → G → ζ → G) (p : ∀ n, Leaf ζ n → ι n)
    (x : G) (d : Leaf ζ n) (z : ζ) :
    walk B p x (n+1) (Fin.cons z d) = B n (p n d) (walk B p x n d) z := by
  rw [walk,Fin.tail_cons,Fin.cons_zero]

variable [Fintype ζ]

theorem branches (f : Leaf ζ (n+1) → ℝ) :
    ∑ d, f d = ∑ d : Leaf ζ n, ∑ z : ζ, f (Fin.cons z d) := by
  classical
  rw [Finset.sum_comm,← Fintype.sum_prod_type' ]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ζ)) _ _ (fun _ => rfl)).symm

variable [PseudoMetricSpace G]

def TreePlan (L : ℕ → ℕ → Set (G → ζ → G)) (A B : ∀ n, ι n → G → ζ → G)
    (δ : ℕ → ℝ) (F : Set G) (a : ℕ → ℕ) :=
  (∀ n, a n < a (n+1)) ∧ (∀ n i, B n i ∈ L (a n) (a (n+1))) ∧
  ∀ (p : ∀ n, Leaf ζ n → ι n) x, x ∈ F → ∀ n d i z,
    dist (B n i (walk B p x n d) z) (A n i (walk B p x n d) z) < δ n

theorem adaptive [∀ n, Finite (ι n)]
    (h : ∀ a n i, Approx (late L a) (A n i))
    (j : F.Finite) (e : ∀ n, 0 < δ n) (a₀ : ℕ) :
    ∃ a B, a 0=a₀ ∧ TreePlan L A B δ F a := by
  obtain ⟨a,B,X,o,r,v,m,w,c⟩ := allocate (fun z f => f z) h j e a₀
  refine ⟨a,B,o,v,m,?_⟩
  intro p x hx n d i z
  apply (dist_le_pi_dist _ _ z).trans_lt
  apply w n i
  clear i z
  induction n with
  | zero => rwa [walk,r]
  | succ n ih =>
    rw [walk]
    exact c n _ _ _ (ih _)

end ClockFlow.Control
