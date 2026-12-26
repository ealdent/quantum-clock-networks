import Formal.RingGrid
import Formal.RingLabs

/-!
The physical input labels of the sixteen selected words. One shared
index per crossing Bell pair. Unused groups never appear in rowEntry.
-/
noncomputable section
namespace RingSignal
open RingRows RingTensor RingLabs RingLocal

def used : Mode → Finset Site
  | .single => {.endA,.endC,.satP,.satQ}
  | .double => {.endA,.endC,.hubB,.satP,.satQ}

abbrev Label (S : Layout) := ∀ i, Input S i

variable {S : Layout} {m : Mode}

def rowEntry (m : Mode) (u : Bras S) (x : Label S) := ∏ i ∈ used m, u i (x i)

end RingSignal

namespace RingCode
open RingRows RingTensor RingSignal RingLabs RingLocal RingPure

def pack {X : Type} [Fintype X] : X ↪ Fin (Fintype.card X) := (Fintype.equivFin X).toEmbedding

def Index : Mode → Type
  | .single => Bit
  | .double => Legs

instance (m : Mode) : Fintype (Index m) :=
  match m with
  | .single => inferInstanceAs (Fintype Bit)
  | .double => inferInstanceAs (Fintype Legs)

instance (m : Mode) : DecidableEq (Index m) :=
  match m with
  | .single => inferInstanceAs (DecidableEq Bit)
  | .double => inferInstanceAs (DecidableEq Legs)

theorem index_card (m : Mode) : Fintype.card (Index m) = dim m := by cases m <;> rfl
theorem dim_pos (m : Mode) : 0 < (dim m : ℝ) := by cases m <;> norm_num [dim,Bit,Legs]

def single (S : Layout) (x y : Four) (i : Bit) : Label S
  | .endA => S.a (x,i)
  | .endC => S.c (y,i)
  | .hubB => S.b (0,0,0)
  | .satP => S.p (hi x,hi y)
  | .satQ => S.q (lo x,lo y)

def double (S : Layout) (x y : Four) (i : Legs) : Label S
  | .endA => S.a (pair (hi y) (hi x),i.1)
  | .endC => S.c (pair (hi y) (lo x),i.2)
  | .hubB => S.b (lo y,i)
  | .satP => S.p (hi x,lo y)
  | .satQ => S.q (lo x,lo y)

def chosen (m : Mode) (S : Layout) (x y : Four) : Index m → Label S :=
  match m with
  | .single => single S x y
  | .double => double S x y

theorem contract (m : Mode) (u : Bras S) (x y : Four) :
    ∑ j, rowEntry m u (chosen m S x y j) = amp m (select u) x y := by
  cases m
  · change ∑ j : Bit, rowEntry .single u (single S x y j) = _
    simp [rowEntry,used,single,Fin.sum_univ_two,amp,raw,RingTensor.dot,select,first]
    ring
  · change ∑ j : Legs, rowEntry .double u (double S x y j) = _
    simp [rowEntry,used,double,Fintype.sum_prod_type,amp,raw,bil,select,first]
    ring

end RingCode
