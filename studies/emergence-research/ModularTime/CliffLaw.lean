import ModularTime.CliffRepeat

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {I : Type*} (R : I → Op H) (g : H) (C : I → I → ℝ)

/-- Labels include the answer. The head of the list is the latest question. -/
def branch : List I → H
  | [] => g
  | i::l => yes (R i) (branch l)

def record : List I → ℝ
  | [] => 1
  | [_] => 1/2
  | i::j::l => weight (C j i) * record (j::l)

def sector (n : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ {x | ∃ l : List I, l.length ≤ n ∧ branch R g l=x}

variable {R g C}

theorem branch_mem {n : ℕ} {l : List I} (h : l.length ≤ n) :
    branch R g l ∈ sector R g n :=
  Submodule.subset_span ⟨l,h,rfl⟩

theorem vanish {A : Op H} {n : ℕ}
    (h : ∀ l : List I, l.length ≤ n → A (branch R g l) = 0)
    (x : H) (hx : x ∈ sector R g n) : A x = 0 := by
  have b : sector R g n ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,z,rfl⟩
    exact LinearMap.mem_ker.mpr (h l z)
  exact LinearMap.mem_ker.mp (b hx)

theorem law_zero (sym : ∀ i j, C i j = C j i)
    {n : ℕ} (ok : ∀ l, List.length l ≤ n+3 → ‖branch R g l‖^2 = record C l)
    (i j : I) (l : List I) (p : l.length ≤ n) :
    surplus (R i) (R j) (C i j) (branch R g l) = 0 := by
  have u := ok (i::j::i::l) (by simp;omega)
  have v := ok (j::i::l) (by simp;omega)
  have w := ok (i::l) (by simp;omega)
  rw [branch,branch,branch,record,record,sym j i] at u
  rw [branch,branch,record] at v
  rw [branch] at w
  rw [surplus,u,v,w]
  ring

/-- Matching the whole depth n+3 law forces the operator relation on the
complex linear span through n, including inaccessible superpositions. -/
theorem truncated (a : ∀ i, Bit (R i)) (sym : ∀ i j, C i j = C j i)
    (other : ∀ i, ∃ k, R k = -R i ∧ ∀ j, C k j = -C i j)
    {n : ℕ} (ok : ∀ l, List.length l ≤ n+3 → ‖branch R g l‖^2 = record C l)
    (i j : I) (x : H) (hx : x ∈ sector R g n) :
    defect (R i) (R j) (C i j) x = 0 := by
  apply vanish _ x hx
  intro l p
  obtain ⟨k,b,h⟩ := other i
  exact force (a i) (a j) (law_zero sym ok i j l p) (by
    simpa only [b,h] using law_zero sym ok k j l p)

theorem entire (a : ∀ i, Bit (R i)) (unit : ‖g‖=1)
    (first : ∀ i, ‖yes (R i) g‖^2=1/2)
    (z : ∀ n i j x, x ∈ sector R g n → defect (R i) (R j) (C i j) x = 0)
    (l : List I) : ‖branch R g l‖^2 = record C l := by
  induction l with
  | nil => simp [branch,record,unit]
  | cons i l ih =>
    cases l with
    | nil => simpa only [branch,record] using first i
    | cons j l =>
      have b := next (a j) (a i) (z l.length j i _ (branch_mem le_rfl))
      rw [branch] at ih
      rw [branch,branch,record,b,ih]

end ModularTime.Clifford

