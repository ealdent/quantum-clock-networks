import Formal.RingReceiver

/-!
Choose the assisting pairs explicitly. A non-hub outgoing edge needs
one link unless it ends at the hub. The hub's two sensing registers and
the remaining Bell halves then label every word exactly once, modulo a
classical bit correction.
-/
noncomputable section
namespace RingStar
open RingObservation RingStation RingTensor RingGraph

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E}

def remote (R : RingHaar.Ring E) (h : E) := (Finset.univ.erase h).erase (R.next.symm h)

theorem remote_card (R : RingHaar.Ring E) (h : E) (many : 2 ≤ Fintype.card E) :
    (remote R h).card = Fintype.card E - 2 := by
  have ne : R.next.symm h ≠ h := by
    rw [Ne,R.next.symm_apply_eq]
    exact RingWiring.distinct R h (n := 1) (by decide) (by omega)
  rw [remote,Finset.card_erase_of_mem (by simp [ne]),Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  omega

structure Star (R : RingHaar.Ring E) (L : Type) where
  hub : E
  src : L ≃ ↥(remote R hub)
  many : 2 ≤ Fintype.card E

def build (R : RingHaar.Ring E) (h : E) (many : 2 ≤ Fintype.card E) :
    Star R (Fin (Fintype.card E - 2)) where
  hub := h
  src := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,remote_card R h many])).symm
  many := many

namespace Star
variable (S : Star R L)

def send (j : L) := (S.src j).val
def pairs (j : L) : E × E := (S.send j,S.hub)

omit [Fintype L] [DecidableEq L] in
theorem far (j : L) : S.send j ≠ S.hub :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp (S.src j).property).2).1

omit [Fintype L] [DecidableEq L] in
theorem reach {i : E} (h : i ≠ S.hub) (d : i ≠ R.next.symm S.hub) :
    ∃ j, S.send j = i := by
  obtain ⟨j,q⟩ := S.src.surjective ⟨i,by simp [remote,h,d]⟩
  exact ⟨j,congrArg Subtype.val q⟩

include S in
omit [DecidableEq L] in
theorem size : 2 + Fintype.card L = Fintype.card E := by
  rw [Fintype.card_congr S.src,Fintype.card_coe,remote_card R S.hub S.many]
  exact Nat.add_sub_of_le S.many

/-- The Bell-measurement mask on the auxiliary register. -/
def shift (i : E) (b : Bit) : Aux L := fun j => if S.send j = i then b else 0

def picked (w : E → Aux L) (s : Finset E) : Aux L :=
  fun j => w (S.send j) j + value s (S.send j)

def port (w : E → Aux L) (s : Finset E) :=
  atSite R S.pairs s (S.picked w s) S.hub

omit [Fintype L] [DecidableEq L] in
theorem unpack (w : E → Aux L) (s : Finset E) :
    S.port w s = ((value s S.hub,value s (R.next.symm S.hub)),S.picked w s) := by
  simp [port,atSite,pairs,hit]

omit [Fintype L] [DecidableEq L] in
theorem injective (w : E → Aux L) : Function.Injective (S.port w) := by
  intro s t eq
  rw [S.unpack,S.unpack,Prod.mk.injEq,Prod.mk.injEq] at eq
  ext i
  rw [← value_one,← value_one]
  suffices value s i = value t i by rw [this]
  by_cases a : i = S.hub
  · exact a.symm ▸ eq.1.1
  by_cases b : i = R.next.symm S.hub
  · exact b.symm ▸ eq.1.2
  obtain ⟨j,rfl⟩ := S.reach a b
  exact add_left_cancel (show w (S.send j) j + value s (S.send j) =
    w (S.send j) j + value t (S.send j) from congrFun eq.2 j)

def decode (w : E → Aux L) : Finset E ≃ Input L :=
  Equiv.ofBijective (S.port w) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨S.injective w,?_⟩
    simp only [Input,Aux,Bit,Fintype.card_finset,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [← S.size,pow_add]
    rfl)

def padded (w : E → Aux L) := ∀ i, i ≠ S.hub → ∀ j, S.send j ≠ i → w i j = 0

omit [Fintype L] [DecidableEq L] in
/-- Nonzero terms in the Bell sum exist exactly for consistent zero
    padding. When they exist they use a unique auxiliary word. -/
theorem support (w : E → Aux L) (s : Finset E) (f : Aux L) :
    (∀ i, i ≠ S.hub → (atSite R S.pairs s f i).2 - S.shift i (value s i) = w i) ↔
    S.padded w ∧ f = S.picked w s := by
  constructor
  · intro h
    constructor
    · intro i hi j d
      have q := congrFun (h i hi) j
      simpa [atSite,hit,pairs,shift,d,Ne.symm hi] using q.symm
    · funext j
      have q := congrFun (h (S.send j) (S.far j)) j
      simpa [atSite,hit,pairs,shift,picked] using (sub_eq_iff_eq_add.mp
        (show (atSite R S.pairs s f (S.send j)).2 j -
          S.shift (S.send j) (value s (S.send j)) j = _ from q))
  · rintro ⟨ok,rfl⟩ i hi
    funext j
    by_cases d : S.send j = i
    · simp [atSite,hit,pairs,shift,picked,d]
    · simp [atSite,hit,pairs,shift,d,Ne.symm hi,ok i hi j d]

end Star
end RingStar
