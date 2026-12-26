import Formal.ClockResidentLocal

/-! A false memory without a precomputed script. At fixed flags the
second model merely permutes the two unobserved sources, site by site.
Across an edge, a previously readable answer may change identity. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def book (A : RecordRule n) (a : Mask n) (u : Data n) : Report (Fin n) :=
  ⟨a,u.2.1,u.2.2,A a u⟩

/-- Ignore the marked seam and count lit immediate neighbours modulo two. -/
def switchAt (a : Mask n) (j : Fin n) : Bool :=
  (decide (0 < j.val) && a (back j)) ^^ (decide (j.val + 1 < n) && a (ahead j))

def swapLamps (s : Mask n) (v : Lamps n) : Lamps n :=
  (fun j => if s j then v.2 j else v.1 j, fun j => if s j then v.1 j else v.2 j)

theorem swapped (s : Mask n) : Function.Involutive (swapLamps s) := by
  intro v
  apply Prod.ext <;> funext j <;> cases e : s j <;> simp [swapLamps,e]

def permute (s : Mask n) : Lamps n ≃ Lamps n :=
  ⟨swapLamps s,swapLamps s,swapped s,swapped s⟩

def wired (s : Mask n → Mask n) (a : Mask n) (u : Data n) : Mask n :=
  plain a (swapLamps (s a) u.1,u.2)

abbrev rival : RecordRule n := wired switchAt

theorem bounded : Within (rival (n := n)) := by
  intro z w j he
  obtain ⟨a,x,y,l,r⟩ := he j (Or.inl rfl)
  have b := (he (back j) (Or.inr (Or.inl rfl))).1
  have c := (he (ahead j) (Or.inr (Or.inr rfl))).1
  simp [rival,wired,plain,world,see,swapLamps,switchAt,a,x,y,l,r,b,c]

def panel (A : RecordRule n) (a : Mask n)
    (E : Report (Fin n) → Report (Fin n) → ℂ) : ℂ :=
  ∑ v : Lamps n, ∑ d : Mask n × Mask n, ∑ e : Mask n × Mask n,
    E (book A a (v,d)) (book A a (v,e))

/-- Even matrix elements mixing different pad and mark words are
indistinguishable if the instrument does not mix different flags.
The expression is the numerator of the Born average after the two
unseen lamp banks have been traced out. -/
theorem same_panel (s : Mask n → Mask n) (a : Mask n)
    (E : Report (Fin n) → Report (Fin n) → ℂ) :
    panel (wired s) a E = panel plain a E :=
  Equiv.sum_comp (permute (s a)) (fun v => ∑ d : Mask n × Mask n, ∑ e : Mask n × Mask n,
    E (book plain a (v,d)) (book plain a (v,e)))

theorem same_words (s : Mask n → Mask n) (a : Mask n)
    (E : Report (Fin n) → ℝ) :
    (∑ u : Data n, E (book (wired s) a u)) = ∑ u : Data n, E (book plain a u) :=
  Equiv.sum_comp ((permute (s a)).prodCongr (Equiv.refl _))
    (fun u => E (book plain a u))

def NextTo (i j : Fin n) := i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem switch_iff (a : Mask n) (i j : Fin n) :
    switchAt (StillGround.flip i a) j ≠ switchAt a j ↔ NextTo i j := by
  have l : 0 < j.val ∧ back j = i ↔ i.val + 1 = j.val := by
    simp only [back, Fin.ext_iff]
    split <;> omega
  have r : j.val + 1 < n ∧ ahead j = i ↔ j.val + 1 = i.val := by
    simp only [ahead, Fin.ext_iff]
    split <;> omega
  simp only [NextTo,← l,← r,switchAt,StillGround.flip]
  have never : ¬(0 < j.val ∧ back j = i ∧ j.val + 1 < n ∧ ahead j = i) := by
    rintro ⟨h,e,g,f⟩
    have := l.mp ⟨h,e⟩
    have := r.mp ⟨g,f⟩
    omega
  by_cases a₁ : 0 < j.val <;> by_cases a₂ : j.val + 1 < n <;>
    by_cases h : back j = i <;> by_cases k : ahead j = i <;>
    simp [a₁,a₂,h,k] at never ⊢

end ClockNetwork.Resident.Ring
