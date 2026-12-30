import ModularTime.CliffFilter

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {I : Type*} {R : I → Op H} {C : I → I → ℝ} {g : H}
  {n : ℕ} {S : Set I} {A : Op H}

def Kills (R : I → Op H) (g : H) (n : ℕ) (A : Op H) :=
  ∀ x, x ∈ sector R g n → A x = 0

def AlgebraOn (R : I → Op H) (g : H) (C : I → I → ℝ) (n : ℕ) :=
  ∀ i j, Kills R g n (defect (R i) (R j) (C i j))

def Stops (R : I → Op H) (g : H) (n : ℕ) (A : Op H) (S : Set I) :=
  ∀ i ∈ S, Kills R g n (A.comp (R i))

theorem Kills.lower (h : Kills R g (n+1) A) : Kills R g n A :=
  fun x u => h x (mono (Nat.le_succ n) u)

theorem Kills.after (h : Kills R g (n+1) A) (i : I) :
    Kills R g n (A.comp (R i)) := fun _ u => h _ (next_sector i u)

theorem Kills.extend (h : Kills R g n A) (k : ∀ i, Kills R g n (A.comp (R i))) :
    Kills R g (n+1) A := by
  intro x y
  apply vanish _ x y
  rintro (_|⟨i,l⟩) b
  · exact h _ (branch_mem (Nat.zero_le _))
  have u : l.length ≤ n := by simpa using b
  have v : A (R i (branch R g l))=0 := k i _ (branch_mem u)
  rw [branch,yes_apply,map_smul,map_add,h _ (branch_mem u),v,add_zero,smul_zero]

theorem commute_cut (h : AlgebraOn R g C (n+1)) (m : Kills R g (n+1) A)
    (k : Stops R g (n+1) A S) (j : I) :
    Stops R g n (A.comp (R j)) S := by
  intro i b x u
  have v := h j i x (mono (Nat.le_succ n) u)
  rw [vector,sub_eq_zero] at v
  have p := congrArg A v
  have w : A (R i (R j x))=0 := k i b _ (next_sector j u)
  rw [map_add,w,add_zero,map_smul,m.lower x u,smul_zero] at p
  exact p

theorem spanning (h : AlgebraOn R g C n) (m : Kills R g n A)
    (k : Stops R g n A S)
    (p : ∀ i, R i g ∈ Submodule.span ℂ ((fun j => R j g) '' S)) :
    Kills R g (n+1) A := by
  induction n generalizing A with
  | zero =>
    have b : Submodule.span ℂ ((fun j => R j g) '' S) ≤ LinearMap.ker A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,v,rfl⟩
      exact LinearMap.mem_ker.mpr (k i v _ (branch_mem (l := []) le_rfl))
    refine m.extend (fun i x u => vanish ?_ x u)
    intro l v
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero v)]
    exact LinearMap.mem_ker.mp (b (p i))
  | succ n ih =>
    exact m.extend (fun j => ih (fun i r => (h i r).lower) (m.after j)
      (commute_cut h m k j))

/-- Add one label to the set of directions already killed when we move
the annihilating operator through a reflection. -/
theorem increase (a : ∀ i, Bit (R i)) (h : AlgebraOn R g C (n+1))
    (m : Kills R g (n+1) A) (k : Stops R g (n+1) A S) (j : I) :
    Stops R g n (A.comp (R j)) (insert j S) := by
  rintro i (rfl|u)
  · intro x v
    simp only [LinearMap.comp_apply,(a i).inv,m.lower _ v]
  · exact commute_cut h m k j i u

/-- With n steps left, n additional first directions suffice. This gives
the dimension cutoff without assuming an exterior representation. -/
theorem cover (a : ∀ i, Bit (R i)) (h : AlgebraOn R g C n)
    (m : Kills R g n A) (k : Stops R g n A S) (B : Finset I) (size : B.card ≤ n)
    (p : ∀ i, R i g ∈ Submodule.span ℂ ((fun j => R j g) '' (S ∪ B))) :
    Kills R g (n+1) A := by
  classical
  induction n generalizing A S B with
  | zero =>
    have y : B=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    exact spanning h m k (by simpa [y] using p)
  | succ n ih =>
    apply spanning h m _ p
    rintro j (u|u)
    · exact k j u
    change j ∈ B at u
    apply ih (fun i r => (h i r).lower) (m.after j) (increase a h m k j) (B.erase j)
    · rw [Finset.card_erase_of_mem u]
      omega
    have e : insert j S ∪ ↑(B.erase j) = S ∪ (B:Set I) := by
      ext i
      simp
      by_cases z : i=j
      · simp [z,u]
      · simp [z]
    rwa [e]

end ModularTime.Clifford

