import Formal.RingMissing

/-!
Use four copies of the terminal coefficient. At each site, flipping a
missing bit permutes even into odd inputs. The permutation is the same
at both ends of each Bell pair. Hence a simultaneous change of summation
indices proves the parity identity directly, even for repeated bits.
-/
noncomputable section
namespace RingCube
open RingMissing RingStation RingGraph RingObservation RingTensor RingProduct

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} {X : Links E L} {g : E → Three} {p : Three → E}

def even (p : Three → E) : Four → Finset E :=
  ![∅,{p 0,p 1},{p 0,p 2},{p 1,p 2}]
def odd (p : Three → E) : Four → Finset E :=
  ![{p 0},{p 1},{p 2},{p 0,p 1,p 2}]

def side (c : Bool) (s : Finset E) := if c then sᶜ else s

def permute (d : Three) : Four → Four :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1]] d

def flip (d : Three) : Equiv.Perm Four where
  toFun := permute d
  invFun := permute d
  left_inv i := by fin_cases d <;> fin_cases i <;> rfl
  right_inv i := by fin_cases d <;> fin_cases i <;> rfl

omit [Fintype E] in
theorem skip (p : Three → E) (d : Three) (i : E) (ne : i ≠ p d) (q : Four) :
    i ∈ even p q ↔ i ∈ odd p (flip d q) := by
  fin_cases d <;> fin_cases q <;>
    simp [even,odd,flip,permute] at ne ⊢ <;> simp [ne]

theorem skip_value (p : Three → E) (d : Three) (i : E) (ne : i ≠ p d) (q : Four) (c : Bool) :
    value (side c (even p q)) i = value (side c (odd p (flip d q))) i := by
  cases c <;> simp [side,value,skip p d i ne q]

def shuffle (X : Links E L) (g : E → Three) : Equiv.Perm (Four → Aux L) where
  toFun f q k := f (flip (g (X k).1) q) k
  invFun f q k := f ((flip (g (X k).1)).symm q) k
  left_inv f := by funext q k; simp
  right_inv f := by funext q k; simp

omit [Fintype L] [DecidableEq L] in
theorem match_site (w : Blind R X p g) (c : Bool) (f : Four → Aux L) (q : Four) (i : E) :
    atSite R X (side c (even p q)) (shuffle X g f q) i =
    atSite R X (side c (odd p (flip (g i) q))) (f (flip (g i) q)) i := by
  rw [site_eq]
  refine ⟨⟨skip_value _ _ _ (w.absent i).1 _ _,skip_value _ _ _ (w.absent i).2 _ _⟩,?_⟩
  intro k hk
  change f (flip (g (X k).1) q) k = _
  have d : g (X k).1 = g i := hk.elim (congrArg g) fun h => (w.same k).trans (congrArg g h)
  rw [d]

def Parity (p : Three → E) (b : Finset E → ℂ) :=
  ∀ c : Bool, (∏ q, b (side c (even p q))) = ∏ q, b (side c (odd p q))

theorem expand (R : RingHaar.Ring E) (X : Links E L) (v : Rows E (Input L))
    (words : Four → Finset E) :
    (∏ q, signal (basis R X) v (words q)) =
    (∏ _q : Four, (↑(coeff (Aux L)) : ℂ)) *
    ∑ f : Four → Aux L, ∏ i, ∏ q, v i (atSite R X (words q) (f q) i) := by
  simp only [signal,reduceBra,Finset.prod_mul_distrib,Fintype.prod_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_comm

theorem cube (w : Blind R X p g) (v : Rows E (Input L)) : Parity p (signal (basis R X) v) := by
  intro c
  rw [expand R X v (fun q => side c (even p q)),expand R X v (fun q => side c (odd p q))]
  congr 1
  rw [← Equiv.sum_comp (shuffle X g)]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.prod_congr rfl
  intro i _
  simp only [match_site w]
  exact Equiv.prod_comp (flip (g i)) (fun q => v i (atSite R X (side c (odd p q)) (f q) i))

end RingCube
