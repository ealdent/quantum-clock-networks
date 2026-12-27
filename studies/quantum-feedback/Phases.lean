import Std
/-!
Order-free obstruction and the graph of active table cells.
Distances count single-coordinate changes. All label types may vary with
the site. Analytic norm bounds and matrix spectra are proved separately.
-/
namespace Phases
variable {I : Type} {X : I → Type} [DecidableEq I]
abbrev Row (X : I → Type) := (i : I) → X i

def put (x : Row X) (i : I) (a : X i) : Row X :=
  fun j => if e : i = j then e ▸ a else x j

theorem at_self (x : Row X) (i : I) (a : X i) : put x i a i = a := by simp [put]
theorem away (x : Row X) (i : I) (a : X i) (j : I) (ne : j ≠ i) :
    put x i a j = x j := by simp [put,ne.symm]
theorem unchanged (x : Row X) (i : I) : put x i (x i) = x := by
  funext j
  by_cases e : j = i
  · subst j; exact at_self x i _
  · exact away _ _ _ _ e

section Obstruction
variable {M : I → Type} (m : (i : I) → X i → M i) (ok : Row X → Prop)

def Exclusive : Prop := ∀ x y, ok x → ok y → x ≠ y →
  ∃ i, m i (x i) = m i (y i) ∧ x i ≠ y i

/-- If every same-memory substitution is free, patch them all. -/
theorem patch (x y : Row X) (hx : ok x)
    (free : ∀ i, m i (x i) = m i (y i) →
        ∀ w, ok w → w i = x i → ok (put w i (y i)))
    (L : List I) :
    ∃ w, ok w ∧ ∀ i, (w i = x i ∨ (w i = y i ∧ m i (x i) = m i (y i))) ∧
       (i ∈ L → m i (x i) = m i (y i) → w i = y i) := by
  classical
  induction L with
  | nil => exact ⟨x,hx,fun i => ⟨Or.inl rfl,by simp⟩⟩
  | cons j l ih =>
    obtain ⟨w,hw,h⟩ := ih
    by_cases e : m j (x j) = m j (y j)
    · have valid : ok (put w j (y j)) := by
        rcases (h j).1 with a|⟨a,_⟩
        · exact free j e w hw a
        · rw [← a,unchanged]; exact hw
      refine ⟨_,valid,?_⟩
      intro i
      by_cases t : i = j
      · subst i
        rw [at_self]
        exact ⟨Or.inr ⟨rfl,e⟩,fun _ _ => rfl⟩
      · rw [away _ _ _ _ t]
        exact ⟨(h i).1,fun u => (h i).2 (by simpa [t] using u)⟩
    · refine ⟨w,hw,fun i => ⟨(h i).1,?_⟩⟩
      intro hi eq
      rcases List.mem_cons.mp hi with a|a
      · subst i; exact absurd eq e
      · exact (h i).2 a eq

/-- Any two valid rows with different memory tuples have a substitution
blocked somewhere, with another site differing between the original rows. -/
theorem blocked (exclusive : Exclusive m ok) (L : List I) (all : ∀ i, i ∈ L)
    (x y : Row X) (hx : ok x) (hy : ok y)
    (change : ∃ j, m j (x j) ≠ m j (y j)) :
    ∃ i, m i (x i) = m i (y i) ∧ x i ≠ y i ∧
      (∃ j, j ≠ i ∧ x j ≠ y j) ∧
      ∃ w, ok w ∧ w i = x i ∧ ¬ok (put w i (y i)) := by
  classical
  obtain ⟨j,diff⟩ := change
  apply Classical.byContradiction
  intro h
  have free : ∀ i, m i (x i) = m i (y i) →
        ∀ w, ok w → w i = x i → ok (put w i (y i)) := by
    intro i same w hw eq
    by_cases e : x i = y i
    · rw [← e, ← eq, unchanged]; exact hw
    · apply Classical.byContradiction
      intro bad
      exact h ⟨i,same,e,⟨j,fun hj => by subst j; contradiction,
        fun a => diff (congrArg _ a)⟩,w,hw,eq,bad⟩
  obtain ⟨w,hw,t⟩ := patch m ok x y hx free L
  have ne : w ≠ y := by
    intro eq
    rcases (t j).1 with a|⟨_,a⟩
    · exact diff (congrArg _ (a.symm.trans (congrFun eq j)))
    · contradiction
  obtain ⟨i,matchI,di⟩ := exclusive w y hw hy ne
  rcases (t i).1 with e|⟨e,_⟩
  · rw [e] at matchI
    exact di ((t i).2 (all i) matchI)
  · exact di e

/-- Holding all other sites fixed forces the local memory to agree. -/
theorem one_fiber (exclusive : Exclusive m ok) (x y : Row X) (hx : ok x)
    (hy : ok y) (i : I) (rest : ∀ j, j ≠ i → x j = y j) :
    m i (x i) = m i (y i) := by
  by_cases e : x = y
  · rw [e]
  obtain ⟨k,eq,diff⟩ := exclusive x y hx hy e
  by_cases t : k = i
  · subst k; exact eq
  · exact absurd (rest k t) diff
end Obstruction

section Graph
/-- Activity is determined by the entries already active at a table. -/
structure Gate (X : I → Type) where
  onAt : Row X → I → Prop
  stable : ∀ x y, (∀ i, onAt x i → x i = y i) → onAt x = onAt y

variable (G : Gate X)

def Only (i : I) (x y : Row X) : Prop := ∀ j, j ≠ i → x j = y j

omit [DecidableEq I] in
theorem inactive (i : I) (x y : Row X) (step : Only i x y)
    (off : ¬G.onAt x i) : G.onAt x = G.onAt y := by
  apply G.stable
  intro j hj
  exact step j (fun e => by subst j; contradiction)

omit [DecidableEq I] in
theorem enabled (i : I) (x y : Row X) (step : Only i x y)
    (on : G.onAt x i) : G.onAt y i := by
  apply Classical.byContradiction
  intro off
  rw [inactive G i y x (fun j h => (step j h).symm) off] at off
  contradiction

inductive Route (G : Gate X) : Nat → Row X → Row X → Prop
  | stay (x : Row X) : Route G 0 x x
  | hop (x y : Row X) (j : I) (on : G.onAt x j) (step : Only j x y) :
       Route G 1 x y
  | join {x y z : Row X} {p q : Nat} :
       Route G p x y → Route G q y z → Route G (p+q) x z

/-- Reach activation then reverse the earlier moves, retaining the changed value. -/
theorem reset (i : I) (w : Row X) (witness : G.onAt w i)
    (x y : Row X) (step : Only i x y) (L : List I)
    (diff : ∀ j, j ≠ i → x j ≠ w j → j ∈ L) :
    ∃ n, n ≤ 2*L.length+1 ∧ Route G n x y := by
  classical
  by_cases live : G.onAt x i
  · exact ⟨1,by omega,.hop x y i live step⟩
  have need : ∃ j, G.onAt x j ∧ x j ≠ w j := by
    apply Classical.byContradiction
    intro no
    have sync := G.stable x w (fun j hj =>
      Classical.byContradiction (fun e => no ⟨j,hj,e⟩))
    rw [sync] at live
    contradiction
  obtain ⟨j,on,miss⟩ := need
  have ji : j ≠ i := fun e => by subst j; contradiction
  have mem := diff j ji miss
  let u := put x j (w j)
  let v := put y j (w j)
  have left : Only j x u := fun k h => (away _ _ _ _ h).symm
  have right : Only j y v := fun k h => (away _ _ _ _ h).symm
  have onY : G.onAt y j := by rw [← inactive G i x y step live]; exact on
  have next : Only i u v := by
    intro k ki
    by_cases kj : k = j
    · subst k; simp [u,v,at_self]
    · exact (left k kj).symm.trans ((step k ki).trans (right k kj))
  have smaller : ∀ k, k ≠ i → u k ≠ w k → k ∈ L.erase j := by
    intro k ki d
    by_cases kj : k = j
    · subst k; exact absurd (at_self x j (w j)) d
    · exact (List.mem_erase_of_ne kj).mpr
        (diff k ki (fun a => d ((left k kj).symm.trans a)))
  have len := List.length_erase_of_mem mem
  have pos : 0 < L.length := List.length_pos_of_mem mem
  obtain ⟨n,bound,route⟩ := reset i w witness u v next (L.erase j) smaller
  exact ⟨1+n+1,by omega,.join (.join (.hop x u j on left) route)
    (.hop v y j (enabled G _ _ _ right onY) (fun k h => (right k h).symm))⟩
termination_by L.length
decreasing_by omega

theorem connected (N : List I) (all : ∀ i, i ∈ N)
    (covers : ∀ i, ∃ w, G.onAt w i)
    (x y : Row X) (L : List I) (diff : ∀ i, x i ≠ y i → i ∈ L) :
    ∃ n, n ≤ L.length*(2*(N.length-1)+1) ∧ Route G n x y := by
  induction L generalizing x with
  | nil =>
    have e : x = y := by
      funext i
      exact Classical.byContradiction fun h => List.not_mem_nil (diff i h)
    subst x
    exact ⟨0,by simp,.stay y⟩
  | cons i l ih =>
    obtain ⟨w,hw⟩ := covers i
    let z := put x i (y i)
    have step : Only i x z := fun j h => (away _ _ _ _ h).symm
    obtain ⟨n,h,r⟩ := reset G i w hw x z step (N.erase i)
      (fun j ji _ => (List.mem_erase_of_ne ji).mpr (all j))
    have rem : ∀ j, z j ≠ y j → j ∈ l := by
      intro j d
      by_cases e : j = i
      · subst j; exact absurd (at_self x i _) d
      · have a := diff j (fun t => d ((step j e).symm.trans t))
        simpa [e] using a
    obtain ⟨k,g,s⟩ := ih z rem
    rw [List.length_erase_of_mem (all i)] at h
    refine ⟨n+k,?_,.join r s⟩
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
end Graph

#print axioms at_self
#print axioms away
#print axioms unchanged
#print axioms patch
#print axioms blocked
#print axioms one_fiber
#print axioms inactive
#print axioms enabled
#print axioms reset
#print axioms connected
end Phases

namespace Phases
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- alpha, g, z, ag, ah and pair are magnitudes. The triangle and
Cauchy--Schwarz bound uses Hermiticity to move the matrix off the small
residual z onto the reference slice g. -/
theorem pairing {alpha g z ag ah pair eps b C : R}
    (decomp : pair ≤ alpha*g*ah + ag*z)
    (na : 0 ≤ alpha) (ng : 0 ≤ g) (nz : 0 ≤ z)
    (a : alpha ≤ b) (small : g ≤ 2*eps) (residual : z ≤ 4*eps*b)
    (ngc : 0 ≤ C) (refg : ag ≤ C) (refh : ah ≤ C) :
    pair ≤ 6*C*eps*b := by
  have t := OrderedRing.mul_le_mul_of_nonneg_left refh (OrderedRing.mul_nonneg na ng)
  have u := OrderedRing.mul_le_mul_of_nonneg_right a ng
  have v := OrderedRing.mul_le_mul_of_nonneg_left small (show 0 ≤ b by grind)
  have p := OrderedRing.mul_le_mul_of_nonneg_right (show alpha*g ≤ b*(2*eps) by grind) ngc
  have r := OrderedRing.mul_le_mul_of_nonneg_right refg nz
  have s := OrderedRing.mul_le_mul_of_nonneg_left residual ngc
  grind

/-- A uniform estimate whose additive error can be made arbitrarily
small. No continuity of the policy controls is assumed. -/
theorem squeeze {a b : R} (test : ∀ e : R, 0 < e → a ≤ b + e) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have h2 : 2*((a-b)/2) = a-b := by grind
  have r := test ((a-b)/2) (by grind)
  grind

theorem small_multiple {a k : R} (pos : 0 ≤ a) (nk : 0 ≤ k)
    (test : ∀ b : R, 0 < b → a ≤ k*b) : a = 0 := by
  by_cases h : a = 0
  · exact h
  have pa : 0 < a := by grind
  have pk : 0 < k+1 := by grind
  have eq : (k+1)*(a/(k+1)) = a := by grind
  have p : 0 < a/(k+1) := by
    by_cases t : 0 < a/(k+1)
    · exact t
    have mul := OrderedRing.mul_nonneg (show 0 ≤ k+1 by grind)
      (show 0 ≤ -(a/(k+1)) by grind)
    grind
  have r := test _ p
  grind

/-- First take local amplitude arbitrarily small at fixed outside
policies. Only then shrink the outside tail b. x is the magnitude of
the tested matrix entry, t the target amplitude, y the tested row and
tail the discarded norm. e absorbs all fixed-outside-policy errors. -/
theorem nested_zero {x C h : R} (nx : 0 ≤ x) (nc : 0 ≤ C) (nh : 0 ≤ h)
    (limits : ∀ b : R, 0 < b →
       ∃ z : R, z ≤ b ∧ ∀ e : R, 0 < e → ∃ t y tail : R,
         1 ≤ 2*t ∧ y ≤ 6*C*z+e ∧ tail ≤ b ∧ x*t ≤ y+h*tail) :
    x = 0 := by
  apply small_multiple (k:=12*C+2*h) nx (by grind)
  intro b pb
  obtain ⟨z,lz,rest⟩ := limits b pb
  apply squeeze
  intro e pe
  have h2 : 2*(e/2) = e := by grind
  obtain ⟨t,y,tail,pt,ly,lt,entry⟩ := rest (e/2) (by grind)
  clear rest limits
  have a := OrderedRing.mul_le_mul_of_nonneg_left pt nx
  have c := OrderedRing.mul_le_mul_of_nonneg_left lz nc
  have d := OrderedRing.mul_le_mul_of_nonneg_left lt nh
  grind

#print axioms pairing
#print axioms squeeze
#print axioms small_multiple
#print axioms nested_zero
end Phases
