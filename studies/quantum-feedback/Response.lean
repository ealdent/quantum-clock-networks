import Std

/-!
Scalar and finite-list certificates for Appendix C.

The hypotheses supplied by finite-dimensional quantum mechanics are the
spectral-centering bound, row residual inequalities, variance upper bound
and sums of squared column norms. We check their consequences in ordered
fields. All probabilities and energies refer to actual ground states.
-/
open Lean.Grind Std
namespace QuantumResponse
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem square_order {a b : F} (nb : 0 ≤ b) (le : a*a ≤ b*b) : a ≤ b := by
  by_cases h : b < a
  · have p := OrderedRing.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
    grind
  · grind

theorem product_order {x y z : F} (nn : 0 ≤ z) (h : z ≤ x) (k : z ≤ y) :
    z*z ≤ x*y := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left h nn
  have b := OrderedRing.mul_le_mul_of_nonneg_left k (show 0 ≤ x by grind)
  grind

theorem root_lower {p q z a : F}
    (pa : a ≤ p) (qa : a ≤ q) (na : 0 ≤ a) (nz : 0 ≤ z) (root : z*z=p*q) : a ≤ z := by
  have h := product_order na pa qa
  exact square_order nz (by grind)

theorem root_upper {p q z a : F}
    (np : 0 ≤ p) (_nq : 0 ≤ q) (pa : p ≤ a) (qa : q ≤ a) (root : z*z=p*q) : z ≤ a := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left qa np
  have g := OrderedRing.mul_le_mul_of_nonneg_left pa (show 0 ≤ a by grind)
  exact square_order (show 0 ≤ a by grind) (by grind)

/-- z is the product of the two overlaps. y is the product of the two
orthogonal-complement norms. err is a probability error per word. -/
theorem centered_lower {p q z y W gap t err : F}
    (np : p ≤ 1) (_nq : q ≤ 1) (_eps : 0 ≤ err) (small : 2*err ≤ 1)
    (ep : 1 ≤ 2*(p+err)) (eq : 1 ≤ 2*(q+err))
    (zz : z*z=p*q) (nz : 0 ≤ z) (yy : y*y=(1-p)*(1-q))
    (ng : 0 ≤ gap) (gw : gap ≤ W)
    (centered : (W+gap)*z ≤ 2*t + (W-gap)*y) : gap ≤ 2*t + 2*W*err := by
  have lo := root_lower (a:=1/2-err) (by grind) (by grind) (by grind) nz zz
  have hi := root_upper (a:=1/2+err) (by grind) (by grind) (by grind) (by grind) yy
  have L := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ W+gap by grind)
  have U := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ W-gap by grind)
  have half : 2*gap*(1/2)=gap := by grind
  grind

/-- The diagonal variance bound in an almost deterministic word f.
W is the full spectral width. mu is its mean energy above the ground.
col is the norm of the column after removing the diagonal. -/
theorem precise_column {W mu col err : F}
    (nw : 0 ≤ W) (small : 2*err ≤ 1)
    (mean : mu ≤ W*err)
    (variance : col*col ≤ W*mu-mu*mu) :
    col*col ≤ W*W*err*(1-err) := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left small nw
  have b := OrderedRing.mul_le_mul_of_nonneg_left mean (show 0 ≤ W-W*err-mu by grind)
  grind

theorem exact_pair {gap col W err : F}
    (ng : 0 ≤ gap) (lower : gap ≤ 2*col) (upper : col*col ≤ W*W*err*(1-err)) :
    gap*gap ≤ 4*W*W*err*(1-err) := by
  have step := product_order ng lower lower
  grind

/-- For two root controls with interchanged large and small amplitudes,
a and b are magnitudes of the invariant matrix elements into the third row. -/
theorem two_settings {a b A B E : F}
    (nb : 0 ≤ B) (le : B ≤ A)
    (left : A*a ≤ B*b+E) (right : A*b ≤ B*a+E) :
    (A-B)*b ≤ E := by
  by_cases h : a ≤ b
  · have p := OrderedRing.mul_le_mul_of_nonneg_left h nb
    grind
  · have p := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ a by grind) nb
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ a by grind)
      (show 0 ≤ A-B by grind)
    grind

theorem three_settings {a b A B E gap W err : F}
    (nb : 0 ≤ B) (le : B ≤ A)
    (left : A*a ≤ B*b+E) (right : A*b ≤ B*a+E)
    (center : gap ≤ 2*b + 2*W*err) :
    (A-B)*(gap-2*W*err) ≤ 2*E := by
  have t := two_settings nb le left right
  have c := OrderedRing.mul_le_mul_of_nonneg_left center (show 0 ≤ A-B by grind)
  grind

def mass {X : Type} (f : X → F) (xs : List X) : F := (xs.map f).sum

theorem mass_mono {X : Type} (u v : X → F) (xs : List X)
    (le : ∀ x ∈ xs, u x ≤ v x) : mass u xs ≤ mass v xs := by
  induction xs with
  | nil => simp [mass]; grind
  | cons a l ih =>
    have h := le a (by simp)
    have t := ih (by intros x m; exact le x (by simp [m]))
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

/-- Sum the individual lower bounds against the total squared column
budget. The distinguished first column is the normalized f branch of
the almost deterministic setting. -/
theorem hidden_budget {X Y : Type}
    (labs : List X) (rest : List Y) (cost row : X → F) (col : Y → F)
    {first W err J : F}
    (req : ∀ i ∈ labs, 0 ≤ cost i ∧ cost i ≤ row i)
    (sum : mass (fun i => row i * row i) labs ≤ first*first +
      mass (fun j => col j * col j) rest)
    (near : first*first ≤ W*W*err*(1-err))
    (norm : ∀ j ∈ rest, 0 ≤ col j ∧ col j ≤ J) :
    mass (fun i => cost i * cost i) labs ≤
      W*W*err*(1-err) + mass (fun _ => J*J) rest := by
  have a := mass_mono (fun i => cost i * cost i) (fun i => row i * row i) labs
    (fun i hi => product_order (req i hi).1 (req i hi).2 (req i hi).2)
  have b := mass_mono (fun j => col j * col j) (fun _ => J*J) rest
    (fun j hj => product_order (norm j hj).1 (norm j hj).2 (norm j hj).2)
  grind

#print axioms square_order
#print axioms product_order
#print axioms root_lower
#print axioms root_upper
#print axioms centered_lower
#print axioms precise_column
#print axioms exact_pair
#print axioms two_settings
#print axioms three_settings
#print axioms mass_mono
#print axioms hidden_budget
end QuantumResponse

namespace QuantumResponse
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Two constrained energies sampled on a segment share supporting slopes.
On each small interval an upper bound for either increment minus the
other is the slope difference times the spacing. -/
theorem slope_telescope (f g s : Nat → F)
    (hi : ∀ k, f (k+1)-f k ≤ s (k+1))
    (lo : ∀ k, s k ≤ g (k+1)-g k) (n : Nat) :
    (f n - f 0) - (g n - g 0) ≤ s n - s 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h := hi k
    have l := lo k
    grind

/-- The difference quotient uses the maximum at all positive test
weights and the maximum after reducing the weight of one edge. -/
theorem active_edge (value smaller amplitude residual : F)
    (full : value = residual + amplitude)
    (reduced : 2*residual + amplitude ≤ 2*smaller)
    (strict : smaller < value) : 0 < amplitude := by grind

/-- If each vector encoding a one-coordinate change has a nonzero
projection that kills every other changed vector and the baseline,
then all coefficients of a vanishing linear combination must be zero.
The equations are supplied after applying those projections. -/
theorem independent_code {I Y : Type} [Field Y] (u c : I → Y) (d z : Y)
    (nonzero : ∀ i, u i ≠ 0) (base : z ≠ 0)
    (project : ∀ i, c i * u i = 0)
    (last : (∀ i, c i = 0) → d*z = 0) : (∀ i, c i = 0) ∧ d = 0 := by
  have h (i : I) : c i = 0 := by
    have n := nonzero i
    exact (Field.of_mul_eq_zero (project i)).resolve_right n
  exact ⟨h,(Field.of_mul_eq_zero (last h)).resolve_right base⟩

/-- Apply Cauchy--Schwarz after writing each norm as a coupling
strength times a square root of the corresponding success probability.
An inductive sum of squares proof avoids assumptions about list length. -/
theorem norm_budget {I : Type} (j w : I → F) (l : List I) :
    let t := mass (fun i => j i*w i) l
    t*t ≤ mass (fun i => j i*j i) l * mass (fun i => w i*w i) l := by
  induction l with
  | nil => simp [mass]; grind
  | cons a l ih =>
    have aux : ∀ r : List I,
      2*j a*w a*mass (fun i => j i*w i) r ≤
      j a*j a*mass (fun i => w i*w i) r +
      w a*w a*mass (fun i => j i*j i) r := by
      intro r
      induction r with
      | nil => simp [mass]; grind
      | cons b r hr =>
        have sq : 0 ≤ (j a*w b - j b*w a)*(j a*w b - j b*w a) := by
          by_cases h : 0 ≤ j a*w b - j b*w a
          · exact OrderedRing.mul_nonneg h h
          · have z : 0 ≤ j b*w a - j a*w b := by grind
            have := OrderedRing.mul_nonneg z z
            grind
        simp only [mass,List.map_cons,List.sum_cons] at *
        grind
    have h := aux l
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

#print axioms slope_telescope
#print axioms active_edge
#print axioms independent_code
#print axioms norm_budget
end QuantumResponse
