import Formal.ClockOverlapContrast

/-! With a *specified* common phase, interference distinguishes the
interior opposite biases. At the two pure orientations even the full
matrix data of arbitrarily many unnamed pairs remain identical. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident MatrixTest
variable {n : ℕ} {i j : Fin n} {f : Word n → ℂ}

def signed (p : ℝ) := (2*p-1)*(2*Real.sqrt p*Real.sqrt (1-p))

theorem signal (ne : i ≠ j) (k : (device n).Fit f) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    two_mean (tensor (Z (contrast i j)) (Y (contrast i j))) (wave i j f p) =
      signed p * (Law.mass f : ℂ)^2 := by
  obtain ⟨l,r⟩ := expectation ne k lo hi
  rw [independent_mean,l,r,signed]
  push_cast
  ring

theorem mirror (p : ℝ) : signed (1-p) = -signed p := by
  simp only [signed,sub_sub_cancel]
  ring

theorem resolves {p q : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    rate p = rate q ∧ signed p = signed q ↔
      p = q ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  constructor
  · rintro ⟨r,s⟩
    rcases (ambiguity p q).mp r with e|e
    · exact Or.inl e
    have t : q = 1-p := by linarith
    rw [t,mirror] at s
    have w : signed p = 0 := by linarith
    by_cases a : p = 0
    · exact Or.inr (Or.inl ⟨a,by linarith⟩)
    by_cases b : p = 1
    · exact Or.inr (Or.inr ⟨b,by linarith⟩)
    have v : 0 < 2*Real.sqrt p*Real.sqrt (1-p) :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_le_of_ne lo (Ne.symm a))))
        (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hi b)))
    have z := (mul_eq_zero.mp w).resolve_right v.ne'
    exact Or.inl (by linarith)
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [rate,signed]

/-- On this support a register exchange is entirely confined to the
two sites of the square. The rest of the paired word agrees exactly. -/
theorem confined (h : 2 ≤ n) (ne : i ≠ j) (k : (device n).Fit f)
    (p : ℝ) (x y : Word n) (seen : wave i j f p (x,y) ≠ 0)
    (d : Fin n) (a : d ≠ i) (b : d ≠ j) : x.cell d = y.cell d := by
  have l (v : Word n) (t : v.flags = StillGround.flip i x.flags ∨
      v.flags = StillGround.flip j x.flags) (u : v.bit = x.bit) (r : v.field = x.field)
      (w : v.left = x.left) (z : v.right = x.right) : x.cell d = v.cell d := by
    rcases t with t|t
    · exact ((one_iff h i v x).mpr ⟨u,r,by simp [t,w,z,StillGround.flip]⟩ d a).symm
    · exact ((one_iff h j v x).mpr ⟨u,r,by simp [t,w,z,StillGround.flip]⟩ d b).symm
  have s := sides i j ne x.flags
  by_cases t : lift (quarter i j) x = y
  · subst y
    exact l _ (s.elim (fun v => Or.inl v.1.1) (fun v => Or.inr v.1.1)) rfl rfl rfl rfl
  by_cases r : (lift (quarter i j)).symm x = y
  · subst y
    exact l _ (s.elim (fun v => Or.inr v.1.2) (fun v => Or.inl v.1.2)) rfl rfl rfl rfl
  rw [wave,superpose,Prod.swap_prod_mk,swapped k _ x y] at seen
  simp [graph,r,t] at seen

/-- Endpoints differ by a bank exchange and a global phase. -/
theorem endpoints (f : Word n → ℂ) (i j : Fin n) (z t : Word n × Word n) :
    entry (wave i j f 0) z t = entry (wave i j f 1) z.swap t.swap := by
  simp [entry,wave,superpose]
  ring_nf
  simp [Complex.I_sq]

end ClockNetwork.Overlap.Pair
