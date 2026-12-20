import Formal.ClockPortSetClosure

/-!
If even the closure has no endpoint or reflected pair, the same minimal budget yields a uniform margin. Compactness bounds the number of changes automatically.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortSet
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}
open PortCut (minor side Active Ordered changes candidates)
variable {T : Set ℝ} {k : ℕ} {z : ℝ}

def Gap (S : Set ℝ) (δ : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, side x ≠ side y → δ ≤ |minor y - minor x|

theorem distance (c : IsCompact S) (e : S.Nonempty) (d : Separated S) :
    ∃ δ : ℝ, 0 < δ ∧ Gap S δ := by
  let f (p : ℝ × ℝ) := dist p.2 (1-p.1)
  have h : Continuous f := continuous_snd.dist (continuous_const.sub continuous_fst)
  obtain ⟨p,b,r⟩ := (c.prod c).exists_isMinOn (e.prod e) h.continuousOn
  have q : p.2 ≠ 1-p.1 := fun u => (d _ b.1).2.2 (u ▸ subset_closure b.2)
  refine ⟨f p,dist_pos.mpr q,fun x a y g j => ?_⟩
  rw [← dist_mirror j]
  exact r (show (x,y) ∈ S ×ˢ S from ⟨a,g⟩)

theorem span (b : Gap S t) (o : Ordered (x::l)) (h : candidates (x::l) ⊆ S) :
    (changes x l : ℝ) * t + minor x < 1/2 := by
  induction l generalizing x with
  | nil => simpa [PortCut.changes] using (o.1 x (by simp)).2
  | cons y l ih =>
    obtain ⟨_,p,r⟩ := PortCut.tail o
    have j := ih r (fun _ g => h (List.mem_cons_of_mem _ g))
    by_cases e : side x = side y
    · rw [PortCut.changes,if_pos e,zero_add]
      linarith
    have v := b x (h (by simp [candidates])) y (h (by simp [candidates])) e
    rw [abs_of_pos (sub_pos.mpr p)] at v
    rw [PortCut.changes,if_neg e,Nat.cast_add,Nat.cast_one]
    linarith

theorem bounded (c : IsCompact S) (e : S.Nonempty) (d : Separated S) : ∃ k, Bound S k := by
  obtain ⟨δ,p,g⟩ := distance c e d
  obtain ⟨k,u⟩ := exists_nat_gt ((1/2)/δ)
  refine ⟨k,fun x l o v => ?_⟩
  have f := span g o v
  have b : (changes x l : ℝ) < k := lt_trans ((lt_div_iff₀ p).mpr
    (show (changes x l : ℝ)*δ < 1/2 by linarith [(o.1 x (by simp)).1])) u
  exact_mod_cast b.le

theorem equal_budget (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    JointMargin S t n ↔ Reads S n ∧ Separated (closure S) := by
  rw [(uniform s e h n).2,(strict s e h n).1,Feasible,Feasible,bound_closure]
  exact ⟨fun ⟨d,p,c⟩ => ⟨⟨d.subset subset_closure,p,c⟩,d⟩,
    fun ⟨⟨_,p,c⟩,d⟩ => ⟨d,p,c⟩⟩

theorem some_margin (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty) (h : t ∈ Set.Ioo (0:ℝ) π) :
    (∃ n, JointMargin S t n) ↔ Separated (closure S) := by
  constructor
  · rintro ⟨n,b⟩
    exact ((equal_budget s e h n).mp b).2
  intro d
  have c := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal s isClosed_Icc)
  obtain ⟨k,p⟩ := bounded c (e.mono subset_closure) d
  obtain ⟨n,g⟩ := (finite_budget s e h).mpr ⟨d.subset subset_closure,k,bound_closure.mp p⟩
  exact ⟨n,(equal_budget s e h n).mpr ⟨g,d⟩⟩

end ClockNetwork.PortSet
