import ClockFlow.TreeBound

/-! Ideal instruments conserve probability on all inputs. The idle
output on the high energy space gives the second estimate. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G ζ : Type*} {ι : ℕ → Type*} {n : ℕ}
    {A B : ∀ n, ι n → G → ζ → G} {L : ℕ → ℕ → Set (G → ζ → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G} {a : ℕ → ℕ}
variable [Fintype ζ] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : Graph G E} {Λ ε : ℝ}

def Instrument (b : Band g Λ) (f : G → ζ → G) :=
  (∀ x y, (∑ z, ‖g.put (f x z-f y z)‖^2) ≤ ‖g.put (x-y)‖^2) ∧
  ∀ x y, (∑ z, ‖b.high (g.rate (f x z-f y z))‖^2) ≤ ‖b.high (g.rate (x-y))‖^2

theorem split (b : Band g Λ) (h : ∀ n i, Instrument b (A n i)) :
    Expense b.err A := by
  refine ⟨fun x y => add_nonneg (norm_nonneg _) (norm_nonneg _),b.weak,b.triangle,?_⟩
  intro n i x y
  let f := A n i
  let l := fun z => ‖g.put (f x z-f y z)‖
  let r := fun z => ‖b.high (g.rate (f x z-f y z))‖
  have d : total (fun z => b.err (f x z) (f y z)) ≤ b.err x y := by
    apply (total_tri (g := l) (k := r)
      (fun z => show 0 ≤ b.err (f x z) (f y z) from
        add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ => le_rfl)).trans
    exact add_le_add (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(h n i).1 x y⟩)
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(h n i).2 x y⟩)
  rw [← total_sq]
  exact pow_le_pow_left₀ (total_nn _) d _

def Success (b : Band g Λ) (A B : ∀ n, ι n → G → ζ → G) (F : Set G) (ε : ℝ) :=
  ∀ p x, x ∈ F → ∀ n,
    total (fun d => b.err (walk B p x n d) (walk A p x n d)) < ε

theorem instruments [Nonempty ζ] [∀ n, Finite (ι n)]
    (b : Band g Λ) (h : ∀ a n i, Approx (late L a) (A n i))
    (k : ∀ n i, Instrument b (A n i)) (j : F.Finite) (e : 0 < ε) (a₀ : ℕ) :
    ∃ a B, a 0=a₀ ∧ TreePlan L A B (allowance ζ ε) F a ∧ Success b A B F ε := by
  obtain ⟨a,B,z,m⟩ := adaptive h j (allowance_pos ζ e) a₀
  refine ⟨a,B,z,m,fun p x hx n => ?_⟩
  exact (many m (split b k) e p hx n).trans_lt (budget e n)

end ClockFlow.Control
