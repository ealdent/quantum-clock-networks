import SplitNodalWickTree
import SplitEvenNodeSafe

/-! Finite displaced Wick commutators of weighted spatial shifts. -/
noncomputable section
namespace ADM.Split.EvenWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open EvenNode (blend DB)
open NodalWick (SafeAt covariance raw_fork)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ} {d : ℝ}

private theorem reverse_pair (t : ℝ) (a b c d : Addr n Slot)
    (hab : a.2.2 ≠ b.2.2) (hcd : c.2.2 ≠ d.2.2) :
    Grid.C t a c * Grid.C t b d = Grid.C t c a * Grid.C t d b := by
  simp only [Grid.C, @eq_comm _ c.1 a.1, @eq_comm _ d.1 b.1,
    @eq_comm _ c.2.1 a.2.1, @eq_comm _ d.2.1 b.2.1]
  split_ifs <;> try simp only [zero_mul, mul_zero]
  cases ha : a.2.2 <;> cases hb : b.2.2 <;> cases hc : c.2.2 <;> cases hd : d.2.2 <;>
    simp [ha, hb, hc, hd] at hab hcd ⊢

/-- Mixed quadratic words need no separation between the two sites. -/
theorem exact_mixed {A : Type} [Ring A] [Algebra ℂ A] {F : Family (Addr n Slot) A}
    {t : ℝ} (hc : F.C = Grid.C t) {P Q : Chart n Slot} (hp : P.On MixedPair)
    (hq : Q.On MixedPair) : Exact F P Q := by
  apply exact_words hp hq
  rintro _ _ ⟨a, b, rfl, hab⟩ ⟨c, e, rfl, hce⟩
  apply F.exact_pair
  rw [hc, reverse_pair t a b c e hab hce, reverse_pair t a b e c hab hce.symm,
    mul_comm (Grid.C t e a)]

theorem safe_dd (x : Raw n) (d r s : ℝ) (X Y : Vec R) :
    SafeAt (Semi.displaced (Fock n) x d) (.fork (DB r X) (DB s Y)) :=
  ⟨trivial, trivial, exact_mixed (covariance x d)
    (EvenNode.mixed_blend n r X) (EvenNode.mixed_blend n s Y)⟩

theorem spatial_leaf (x : Raw n) (d r : ℝ) (X : Vec R) :
    Grid.gram 1 (Semi.raw [DB r X] d x 1) = ((blend r X).grid n x : ℂ) :=
  NodalWick.leaf x d (blend r X)

theorem dd (x : Raw n) (hd : d ≠ 0) (r s : ℝ) (X Y : Vec R) :
    Grid.gram 1 (Semi.raw [.fork (DB r X) (DB s Y)] d x 1) =
      (poisson ((blend r X).grid n) ((blend s Y).grid n) x : ℂ) :=
  (safe_dd x d r s X Y).expectation x hd

theorem dd_commutator (x : Raw n) (hd : d ≠ 0) (r s : ℝ) (X Y : Vec R) :
    Grid.gram 1 (Semi.Test.D d (Semi.raw [DB r X] d x) (Semi.raw [DB s Y] d x) 1) =
      (poisson ((blend r X).grid n) ((blend s Y).grid n) x : ℂ) := by
  rw [← raw_fork, dd x hd]

theorem dd_probes (x : Raw n) (hd : d ≠ 0) (r s : ℝ) (X Y : Vec R) (es : List E)
    (he : ∀ e ∈ es, degree e ≤ 1) :
    Grid.gram 1 (Semi.raw [W.probe (.fork (DB r X) (DB s Y)) es] d x 1) =
      ((W.probe (.fork (DB r X) (DB s Y)) es).grid n x : ℂ) :=
  ((safe_dd x d r s X Y).probes es he).expectation x hd

#print axioms exact_mixed
#print axioms safe_dd
#print axioms spatial_leaf
#print axioms dd
#print axioms dd_commutator
#print axioms dd_probes

end ADM.Split.EvenWick
