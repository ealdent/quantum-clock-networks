import LieCompressFinite

/-! # Preserving all pulse controls while constraining finitely many labels -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Filter
open scoped Matrix.Norms.L2Operator

variable {ι κ E : Type}

def Bracket.rename (f : κ → ι) : Bracket κ → Bracket ι
  | gen i => gen (f i)
  | comm x y => comm (rename f x) (rename f y)

theorem Bracket.rename_degree (f : κ → ι) (q : Bracket κ) :
    (q.rename f).degree = q.degree := by
  induction q with
  | gen _ => rfl
  | comm x y hx hy => rw [rename,degree,degree,hx,hy]

theorem Bracket.rename_eval [Fintype E] (f : κ → ι) (q : Bracket κ) (A : ι → Mat E) :
    (q.rename f).eval A = q.eval (fun i => A (f i)) := by
  induction q with
  | gen _ => rfl
  | comm x y hx hy => rw [rename,eval,eval,hx,hy]

theorem Bracket.rename_expand {Y : Type} [Sub Y] (f : κ → ι) (q : Bracket κ)
    (F : List ι → Y) :
    (q.rename f).expand F = q.expand (fun w => F (w.map f)) := by
  induction q generalizing F with
  | gen _ => rfl
  | comm x y hx hy =>
    rw [rename,expand,expand,hx]
    apply x.expand_eq
    intro u _
    rw [hy]
    exact y.expand_eq fun v _ => by rw [List.map_append,List.map_append]

theorem RealData.rename {F : List ι → Mat E} (hF : RealData F) (f : κ → ι) :
    RealData (fun w => F (w.map f)) := by
  refine ⟨hF.empty,?_⟩
  intro w
  rw [List.map_reverse,hF.reverse]

theorem Bracket.exhaust (q : Bracket ι) (s : ℕ → Set ι)
    (h : ∀ i, ∀ᶠ n in atTop, i ∈ s n) :
    ∀ᶠ n in atTop, ∃ p : Bracket (s n), p.rename Subtype.val = q := by
  induction q with
  | gen i =>
    filter_upwards [h i] with n hn
    exact ⟨gen ⟨i,hn⟩,rfl⟩
  | comm x y hx hy =>
    filter_upwards [hx,hy] with n hn hm
    obtain ⟨p,hp⟩ := hn
    obtain ⟨q,hq⟩ := hm
    exact ⟨comm p q,by rw [rename,hp,hq]⟩

/-- A finite set of labels carries all prescribed brackets up to degree d.
The pulse estimates apply even to sequences using labels outside this set. -/
theorem patch [Fintype E] [DecidableEq E] (s : Set ι) [Fintype s] [DecidableEq s]
    (d : ℕ) {F : List ι → Mat E} (hF : RealData F)
    {B : ι → Mat E} (hB : ∀ i, (B i).IsHermitian) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ R : ι → Mat (E ⊕ Hidden s E d), (∀ i, (R i).IsHermitian) ∧
      (∀ q : Bracket s, q.degree ≤ d →
        compress (low E (Hidden s E d)) ((q.rename Subtype.val).eval R) =
          (q.rename Subtype.val).expand F) ∧
      ∀ a : List (ι × ℝ), ‖drive R a * low E (Hidden s E d) -
        low E (Hidden s E d) * drive B a‖ ≤ 2*e := by
  classical
  let c := Real.sqrt (1-e^2)
  have hc : c^2 + e^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [he,he'])]
    ring
  have h₁ : c ≠ 1 := by intro k;rw [k] at hc;nlinarith only [hc,sq_pos_of_pos he]
  obtain ⟨G,hG,hcorr⟩ := hF.correct hB (c^2) (sq_pos_of_pos he).ne'
  obtain ⟨r,V,hV,hq⟩ := (hidden_lie d (hG.rename (Subtype.val : s → ι))).exists
  obtain ⟨S,hS,hs,hx⟩ := swap_low hV hc h₁
  let A : ι → Mat (Hidden s E d) := fun i => if h : i ∈ s then high E d r (⟨i,h⟩ : s) else 0
  have ha (i : ι) : (A i).IsHermitian := by
    unfold A
    split
    · exact high_hermitian _ _ _ _
    · exact isHermitian_zero
  have hu : (fun i : s => A i.val) = high E d r := by
    funext i
    simp [A,i.property]
  refine ⟨fun i => blend S (B i) (A i),fun i => blend_hermitian hS (hB i) (ha i),?_,?_⟩
  · intro q hd
    rw [blend_eval hs,blend_low hS hx,q.rename_eval Subtype.val A,hu,hq q hd,
      ← q.rename_expand Subtype.val G,hcorr]
  intro a
  rw [drive_blend hs]
  exact blend_bound hS hs hx hV he (unitary.mem_iff.mp (drive_unitary hB a)).1
    (unitary.mem_iff.mp (drive_unitary ha a)).1

#print axioms Bracket.rename
#print axioms Bracket.rename_degree
#print axioms Bracket.rename_eval
#print axioms Bracket.rename_expand
#print axioms RealData.rename
#print axioms Bracket.exhaust
#print axioms patch
end ADM.Quantum.LieCompress
