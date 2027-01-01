import ClockFlow.LateGates

/-! One increasing schedule works for every choice sequence.
Operators are approximated on the actual reachable states. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G : Type*} [NormedAddCommGroup G] {ι : ℕ → Type*} [∀ n, Finite (ι n)]
    {A B : ∀ n, ι n → G → G} {L : ℕ → ℕ → Set (G → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G}

def late {Y : Type*} (L : ℕ → ℕ → Set (G → Y)) (a : ℕ) :=
  {f : G → Y | ∀ᶠ b in atTop, f ∈ L a b}

omit [NormedAddCommGroup G] in
theorem allocate {Y ζ : Type*} [PseudoMetricSpace Y] [Finite ζ]
    {A : ∀ n, ι n → G → Y} {L : ℕ → ℕ → Set (G → Y)}
    (out : ζ → Y → G) (h : ∀ a n i, Approx (late L a) (A n i))
    (j : F.Finite) (e : ∀ n, 0 < δ n) (a₀ : ℕ) :
    ∃ (a : ℕ → ℕ) (B : ∀ n, ι n → G → Y) (X : ℕ → Set G),
      a 0=a₀ ∧ X 0=F ∧ (∀ n, a n < a (n+1)) ∧
      (∀ n i, B n i ∈ L (a n) (a (n+1))) ∧
      (∀ n i, ∀ x ∈ X n, dist (B n i x) (A n i x) < δ n) ∧
      ∀ n i z, ∀ x ∈ X n, out z (B n i x) ∈ X (n+1) := by
  let S := {X : Set G // X.Finite}
  have one (n : ℕ) (u : ℕ × S) :
      ∃ (b : ℕ) (k : ι n → G → Y), u.1 < b ∧ (∀ i, k i ∈ L u.1 b) ∧
      ∀ i, ∀ y ∈ u.2.val, dist (k i y) (A n i y) < δ n := by
    choose k m w using fun i => h u.1 n i _ u.2.property _ (e n)
    have z : ∀ᶠ b in atTop, ∀ i, k i ∈ L u.1 b := eventually_all.mpr m
    obtain ⟨b,v,r⟩ := ((eventually_gt_atTop u.1).and z).exists
    exact ⟨b,k,v,r,w⟩
  choose b k v m w using one
  let next (n : ℕ) (u : ℕ × S) : ℕ × S :=
    (b n u, ⟨⋃ i, ⋃ z, (out z ∘ k n u i) '' u.2.val,
       finite_iUnion (fun i => finite_iUnion (fun z => u.2.property.image _))⟩)
  let s : ℕ → ℕ × S := Nat.rec (motive := fun _ => ℕ × S) (a₀,⟨F,j⟩) next
  let B : ∀ n, ι n → G → Y := fun n => k n (s n)
  refine ⟨fun n => (s n).1,B,fun n => (s n).2.val,rfl,rfl,fun n => v n (s n),
    fun n => m n (s n),fun n => w n (s n),?_⟩
  intro n i z x hx
  change out z (B n i x) ∈ ⋃ i, ⋃ z, (out z ∘ B n i) '' (s n).2.val
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,_,hx,rfl⟩⟩

def tail (L : ℕ → ℕ → Set (G → G)) (a : ℕ) :=
  late L a

def run (B : ∀ n, ι n → G → G) (p : ∀ n, ι n) (x : G) : ℕ → G
  | 0 => x
  | n+1 => B n (p n) (run B p x n)

def Plan (L : ℕ → ℕ → Set (G → G)) (A B : ∀ n, ι n → G → G)
    (δ : ℕ → ℝ) (F : Set G) (a : ℕ → ℕ) :=
  (∀ n, a n < a (n+1)) ∧ (∀ n i, B n i ∈ L (a n) (a (n+1))) ∧
  ∀ (p : ∀ n, ι n) x, x ∈ F → ∀ n, ∀ i,
    dist (B n i (run B p x n)) (A n i (run B p x n)) < δ n

theorem schedule (h : ∀ a n i, Approx (tail L a) (A n i))
    (j : F.Finite) (e : ∀ n, 0 < δ n) (a₀ : ℕ) :
    ∃ a B, a 0=a₀ ∧ Plan L A B δ F a := by
  obtain ⟨a,B,X,o,r,v,m,w,d⟩ := allocate (fun (_ : Unit) => id) h j e a₀
  refine ⟨a,B,o,v,m,?_⟩
  intro p x hx n i
  apply w n i
  clear i
  induction n with
  | zero => rwa [run,r]
  | succ n ih => exact d n (p n) () _ ih

end ClockFlow.Control
