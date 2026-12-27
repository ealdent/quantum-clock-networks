import Std

/-!
Real-scalar part of the collective quantum magnet proof. The ring is
arbitrary. The input inequalities are spelled out so that no facts
about the spectrum or physical interpretation are imported as axioms.
X,Y,Z refer to *normalized* collective Pauli operators.
-/
open Lean.Grind Std
open Lean.Grind.OrderedRing
namespace ArrowTransition
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- moment constraints on a normalized state. e = 1/N, a = E |Y|. -/
structure Moments (e x xx yy zz a : R) : Prop where
  casimir : xx + yy + zz ≤ 1 + 2*e
  xvar : x^2 ≤ xx
  yvar : a^2 ≤ yy
  yabs : yy ≤ a
  ypos : 0 ≤ a
  zpos : 0 ≤ zz
  xmax : x ≤ 1

variable {e x xx yy zz a g loss : R}

theorem energy_certificate (M : Moments e x xx yy zz a)
    (trial : 1+g^2 ≤ yy + 2*g*x + loss) :
    (xx - 2*g*x + g^2) + zz ≤ 2*e + loss ∧
    (x-g)^2 ≤ 2*e + loss := by
  have h := M.casimir
  have v := M.xvar
  have p := M.zpos
  have id : (x-g)^2 = x^2 - 2*g*x + g^2 := by grind
  rw [id]
  grind

/-- A phase with an extensive branch imbalance persists under an
operator norm perturbation of size loss*N/4. The variational comparison
to an unperturbed trial vector supplies the hypothesis 'trial'. -/
theorem robust_order (M : Moments e x xx yy zz a) (hg : 0 ≤ g)
    (trial : 1+g^2 ≤ yy + 2*g*x + loss)
    {d : R} (hd : 0 ≤ d) (herr : 2*e+loss ≤ d^2) :
    1-g^2-loss-2*g*d ≤ a := by
  have h := (energy_certificate M trial).2
  have b : x-g ≤ d := by
    apply Classical.byContradiction
    intro hn
    have ht : 0 < (x-g-d)*(x-g+d) := mul_pos (by grind) (by grind)
    have heq : (x-g-d)*(x-g+d) = (x-g)^2 - d^2 := by grind
    rw [heq] at ht
    grind
  have h1 := mul_le_mul_of_nonneg_left b hg
  have id : g*(x-g) = g*x-g^2 := by grind
  rw [id] at h1
  have ha := M.yabs
  have id2 : 2*g*d = 2*(g*d) := by grind
  have id3 : 2*g*x = 2*(g*x) := by grind
  rw [id2]
  rw [id3] at trial
  grind

/-- Uniform high-field bound including criticality.
The +X trial gives the second inequality in the hypotheses. -/
theorem disordered (M : Moments e x xx yy zz a) (hg : 1 ≤ g)
    (trial : 2*g ≤ yy + 2*g*x + loss) :
    (1-x)^2 + 2*(g-1)*(1-x) ≤ 2*e+loss ∧
    (1-x)^2 ≤ 2*e+loss ∧
    a^2 ≤ 2*e+2*(1-x) := by
  have h := M.casimir
  have v := M.xvar
  have p := M.zpos
  have hy := M.yvar
  have b := M.xmax
  have hn : 0 ≤ 2*(g-1)*(1-x) :=
    mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
  have id : (1-x)^2 + 2*(g-1)*(1-x) = x^2 - 1 + 2*g - 2*g*x := by grind
  have sq : 0 ≤ (1-x)^2 := sq_nonneg
  have id2 : (1-x)^2 = 1 - 2*x + x^2 := by grind
  rw [id]
  grind

/-- The row-sum deficit for the tridiagonal ground-state equation.
u^2=1-y^2+2/N. 'w' is the normalized off-diagonal row sum. -/
theorem forbidden_row {y u w L c : R}
    (hu : u^2 = 1 - y^2 + 2*e)
    (hw : w ≤ 2*g*u) (he : 1 + g^2 ≤ L)
    (sep : c + 2*e ≤ (u-g)^2) : w + c ≤ L - y^2 := by
  have id : (u-g)^2 = u^2 + g^2 - 2*g*u := by grind
  rw [id, hu] at sep
  grind

/-- A scalar maximum principle, stated for rows bounded by a subunit
contraction. The neighbors can be different at every recursive step. -/
theorem step_bound {l r f fl fr D q B : R}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hd : 0 < D)
    (hs : l+r ≤ D*q) (hf : D*f = l*fl+r*fr)
    (hb : 0 ≤ B) (h1 : fl ≤ B) (h2 : fr ≤ B) : f ≤ q*B := by
  have u := mul_le_mul_of_nonneg_left h1 hl
  have v := mul_le_mul_of_nonneg_left h2 hr
  have t := mul_le_mul_of_nonneg_right hs hb
  have id : (l+r)*B = l*B+r*B := by grind
  have id2 : D*q*B = D*(q*B) := by grind
  rw [id, id2] at t
  apply Classical.byContradiction
  intro hn
  have hh := mul_lt_mul_of_pos_left (show q*B < f by grind) hd
  grind

/-- Depth d means that EVERY walk of length strictly less than d
from this row stays in the forbidden set. Use zero coefficients for a
missing neighbor. The amplitude bound is exponential in that depth. -/
theorem amplitude {I : Type} (f : I → R) (L Rgt : I → I)
    (depth : I → Nat → Prop) (l r D : I → R)
    (q : R) (hq : 0 ≤ q) (norm : ∀ i, f i ≤ 1)
    (row : ∀ i n, depth i (n+1) →
      depth (L i) n ∧ depth (Rgt i) n ∧
      0 ≤ l i ∧ 0 ≤ r i ∧ 0 < D i ∧ l i+r i ≤ D i*q ∧
      D i*f i = l i*f (L i)+r i*f (Rgt i)) :
    ∀ n i, depth i n → f i ≤ q^n := by
  intro n
  induction n with
  | zero =>
    intro i _
    have he : q^0 = 1 := by grind
    rw [he]
    exact norm i
  | succ n ih =>
    intro i hh
    obtain ⟨a1, a2, b1, b2, b3, b4, b5⟩ := row i n hh
    have nn : ∀ k : Nat, 0 ≤ q^k := by
      intro k
      induction k with
      | zero => have he : q^0 = 1 := by grind
                rw [he]; grind
      | succ k ihk =>
        have he : q^(k+1) = q*q^k := by grind
        rw [he]
        exact mul_nonneg hq ihk
    have he : q^(n+1) = q*q^n := by grind
    rw [he]
    exact step_bound b1 b2 b3 b4 b5 (nn n) (ih _ a1) (ih _ a2)

#print axioms energy_certificate
#print axioms robust_order
#print axioms disordered
#print axioms forbidden_row
#print axioms step_bound
#print axioms amplitude
end ArrowTransition
