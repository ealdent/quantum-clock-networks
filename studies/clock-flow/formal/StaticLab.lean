import ClockFlow.StaticFactor
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

/-! Eliminate the auxiliary projection from the finite laboratory test.
A finite family of subalgebras is allowed to permute under rephasings.
Taking roots in the phase group fixes each member separately. -/
noncomputable section
namespace ClockFlow.Static
open Matrix Real
variable {I S : Type*} [Fintype I] [DecidableEq I]

def twist (i : I) (t : ℝ) (X : Matrix I I ℂ) :=
  Matrix.of (rephase (fun j => if j = i then t else 0) X)

omit [Fintype I] in
theorem twist_add (i : I) (t r : ℝ) (X : Matrix I I ℂ) :
    twist i t (twist i r X) = twist i (t+r) X := by
  ext j k
  simp only [twist,of_apply,rephase,phase,mul_assoc,← Complex.exp_add]
  congr 2
  split_ifs <;> push_cast <;> ring

def Preserved (B : Lab I) := ∀ i t X, X ∈ B → twist i t X ∈ B

def Family (M : S → Lab I) : Prop :=
  ∀ i t, ∃ e : Equiv.Perm S, ∀ s X, X ∈ M s → twist i t X ∈ M (e s)

theorem fixed [Fintype S] {M : S → Lab I} (h : Family M) (s : S) :
    Preserved (M s) := by
  classical
  intro i t X hx
  let N := Fintype.card (Equiv.Perm S)
  have n : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  let r := t/N
  obtain ⟨e,k⟩ := h i r
  have p (m : ℕ) : twist i (m*r) X ∈ M ((e^m) s) := by
    induction m with
    | zero =>
      have a : twist i (↑(0:ℕ)*r) X = X := by
        ext
        simp [twist,rephase,phase]
      simpa only [a,pow_zero,Equiv.Perm.one_apply] using hx
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ,add_mul,one_mul,add_comm,← twist_add]
      exact k _ _ ih
  have g := p N
  rw [show (N:ℝ)*r=t from by unfold r; field_simp, show e^N = 1 from pow_card_eq_one] at g
  exact g

def across (i : I) (X : Matrix I I ℂ) := X - twist i π X

def rowPart (i : I) (X : Matrix I I ℂ) :=
  (4:ℂ)⁻¹ • (across i X - Complex.I • twist i (π/2) (across i X))

theorem phase_pi : phase π = -1 := Complex.exp_pi_mul_I
theorem phase_half : phase (π/2) = Complex.I := by
  simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  simpa [phase] using (phase_diff 0 x).symm

omit [Fintype I] in
theorem row_formula (i a b : I) (X : Matrix I I ℂ) :
    rowPart i X a b = if a=i ∧ b≠i then X a b else 0 := by
  have z : phase 0 = 1 := by simp [phase]
  by_cases u : a=i <;> by_cases v : b=i <;>
    simp [rowPart,across,twist,rephase,u,v,phase_neg,z,phase_pi,phase_half] <;>
    ring_nf <;> simp [Complex.I_sq]
  ring

theorem extract (B : Lab I) (h : Preserved B) : ContainsUnits B := by
  intro X hx i j ne live
  have k : across i X ∈ B := B.sub_mem hx (h i π _ hx)
  have r : rowPart i X ∈ B := B.smul_mem (B.sub_mem k (B.smul_mem (h i (π/2) _ k) _)) _
  have m : across j (rowPart i X) ∈ B := B.sub_mem r (h j π _ r)
  have id : (2 * X i j)⁻¹ • across j (rowPart i X) = Matrix.single i j 1 := by
    ext a b
    by_cases u : a = i
    · subst a
      by_cases w : b = j
      · subst b
        simp [across,twist,rephase,row_formula,ne,Ne.symm ne,phase_neg,phase_pi]
        field_simp
        ring
      have z : phase 0 = 1 := by simp [phase]
      simp [across,twist,rephase,ne,w,z,Ne.symm w]
    simp [across,twist,rephase,row_formula,u,Ne.symm u]
  rw [← id]
  exact B.smul_mem m _

theorem no_canonical_factor [Fintype S] {M : S → Lab I}
    (h : Family M) (s : S) (f : Factor (M s)) :
    (∀ X ∈ M s, ∃ z : ℂ, X = z • (1 : Matrix I I ℂ)) ∨ M s = ⊤ :=
  factor_choice f (extract _ (fixed h s))

end ClockFlow.Static
