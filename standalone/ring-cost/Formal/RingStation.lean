import Formal.RingWiring
import Formal.RingTransfer

/-!
The original station inputs. An oriented sensing edge i carries its
excitation at i for bit 1, and at next i for bit 0. We relabel the
second register by complement so both ends read the same bit. Each
assigned Bell pair has a common computational value at both endpoints.
Unused registers are padded by 0. Padding is local and fixed.
-/
noncomputable section
namespace RingStation
open RingGraph RingWiring RingLocal RingObservation RingTensor RingGrid
open RingBundle RingRows RingSignal

abbrev Aux (L : Type) := L → Bit
abbrev Input (L : Type) := (Bit × Bit) × Aux L

variable {E L : Type} [Fintype E] [DecidableEq E] {R : RingHaar.Ring E} {X : Links E L}

def value (s : Finset E) (i : E) : Bit := if i ∈ s then 1 else 0

omit [Fintype E] in
theorem value_one (s : Finset E) (i : E) : value s i = 1 ↔ i ∈ s := by simp [value]

theorem value_word (g : E → Four) (x y : Four) (i : E) :
    value (word g x y) i = digit x y (g i) := by
  simp only [value,mem_word]
  generalize digit x y (g i) = b
  fin_cases b <;> decide

def atSite (R : RingHaar.Ring E) (X : Links E L) (s : Finset E) (f : Aux L) (i : E) : Input L :=
  ((value s i,value s (R.next.symm i)),fun k => if hit X i k then f k else 0)

def basis (R : RingHaar.Ring E) (X : Links E L) : Basis E (Aux L) (Input L) where
  toFun r := atSite R X r.1 r.2
  inj' := by
    rintro ⟨s,f⟩ ⟨t,h⟩ eq
    change atSite R X s f = atSite R X t h at eq
    apply Prod.ext
    · ext i
      rw [← value_one,← value_one]
      exact iff_of_eq (congrArg (· = (1 : Bit))
        (congrArg (fun r => (r i).1.1) eq))
    · funext k
      have d := congrArg (fun r => (r (X k).1).2 k) eq
      simpa [atSite,hit] using d

omit [Fintype E] in
theorem site_eq (R : RingHaar.Ring E) (X : Links E L)
    (s t : Finset E) (f h : Aux L) (i : E) :
    atSite R X s f i = atSite R X t h i ↔
    (value s i = value t i ∧ value s (R.next.symm i) = value t (R.next.symm i)) ∧
    ∀ k, hit X i k → f k = h k := by
  simp only [atSite,Prod.mk.injEq,funext_iff]
  apply and_congr_right
  intro _
  exact forall_congr' fun k => by by_cases a : hit X i k <;> simp [a]

def touches (p : Site) (r : Site × Site) := r.1 = p ∨ r.2 = p

def See {A : Type} (p : Site) (r : A → Site × Site) (f g : A → Bit) :=
  ∀ i, touches p (r i) → f i = g i

omit [Fintype E] in
/-- Access to a collection of sites is exactly access to the incident
    sensing and assisting bits. This also proves injectivity of every
    selected local column by reading back the physical strings. -/
theorem access (R : RingHaar.Ring E) (X : Links E L) (lab : E → Site) (p : Site)
    (s t : Finset E) (f h : Aux L) :
    (∀ i, lab i = p → basis R X (s,f) i = basis R X (t,h) i) ↔
    See p (route R lab) (value s) (value t) ∧ See p (assist X lab) f h := by
  change (∀ i, lab i = p → atSite R X s f i = atSite R X t h i) ↔ _
  simp only [site_eq]
  constructor
  · intro d
    constructor
    · intro i hi
      rcases hi with hi|hi
      · exact (d i hi).1.1
      · simpa using (d (R.next i) hi).1.2
    · intro k hk
      rcases hk with hk|hk
      · exact (d (X k).1 hk).2 k (Or.inl rfl)
      · exact (d (X k).2 hk).2 k (Or.inr rfl)
  · rintro ⟨a,b⟩ i hi
    refine ⟨⟨a i (Or.inl hi),a _ (Or.inr ?_)⟩,?_⟩
    · change lab (R.next (R.next.symm i)) = p
      simpa using hi
    · rintro k (hk|hk)
      · exact b k (Or.inl (congrArg lab hk |>.trans hi))
      · exact b k (Or.inr (congrArg lab hk |>.trans hi))

def visible (p : Site) (u v : Site) (a b : Bit) := touches p (u,v) → a = b

theorem reversed {p u v : Site} {a b : Bit} {r : Site × Site}
    (h : joins r u v) : (touches p r → a = b) ↔ visible p u v a b := by
  rcases h with rfl|rfl <;> simp [visible,touches,or_comm]

end RingStation
