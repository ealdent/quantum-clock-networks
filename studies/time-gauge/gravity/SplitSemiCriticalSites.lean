import SplitSemiScale
import SplitThreeCompare

/-! # Commuting kinetic and commuting potential densities -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- Wick quantize a single smeared density at a fixed cutoff. -/
def density (j : ℕ) (e : E) (f : R) : End :=
  W.action (.mul (.coeff f) e) j

theorem density_smear (j : ℕ) (e : E) (f : R) :
    density j e f = smear (W.index j) f
      (fun x => (expand (W.index j) e x).wick (Fock (W.index j))) := by
  have h {n : ℕ} (a : ℝ) (P : Chart n Slot) :
      ((Block.atom a []).prod P).wick (Fock n) = (a : ℂ) • P.wick (Fock n) := by
    simp [Block.wick, Block.prod, Block.atom, Finset.smul_sum, mul_smul]
  simp only [density, W.action, grid, Block.wick_scale, Block.wick_collect, expand,
    ← show Fock (W.index j) = W.system (W.index j) Slot from rfl,
    h, smear, Complex.ofReal_inv, sample]

theorem normal_split (j : ℕ) (f : R) :
    W.action (normal f) j = density j kinetic f + density j potential f :=
  wick_smeared_add (Fock (W.index j)) f kinetic potential

private theorem wick_commute {J K : List (Addr n Slot) → Prop} {P Q : Chart n Slot}
    (hp : P.On J) (hq : Q.On K)
    (hs : ∀ l m, J l → K m → ∀ a ∈ l, ∀ b ∈ m, symp n a b = 0) :
    Repeat.act (P.wick (Fock n)) (Q.wick (Fock n)) = 0 := by
  rw [act_def, Block.wick, Block.wick, Finset.sum_mul, Finset.mul_sum]
  apply smul_eq_zero_of_right
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k hk => ?_
  by_cases p : P.c i = 0
  · simp [p]
  by_cases q : Q.c k = 0
  · simp [q]
  have e := (Fock n).commutes (P.w i) (Q.w k) (by
    intro a ha b hb
    apply sub_eq_zero.mp
    rw [W.quantum_law n Slot, hs _ _ (hp i hi p) (hq k hk q) a ha b hb]
    simp)
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, e, smul_comm]

private theorem smear_commute (f g : R) (A : Cell n → End)
    (h : ∀ x y, Repeat.act (A x) (A y) = 0) :
    Repeat.act (smear n f A) (smear n g A) = 0 := by
  have e (x : Cell n) : Repeat.act (A x) (smear n g A) = 0 := by
    simp only [smear, map_smul, map_sum, h, smul_zero, Finset.sum_const_zero]
  have k (x : Cell n) : Repeat.act (smear n g A) (A x) = 0 := by
    rw [act_flip, e, neg_zero]
  rw [act_flip]
  unfold smear at k ⊢
  simp only [map_smul, map_sum, k, smul_zero, Finset.sum_const_zero, neg_zero]

private theorem act_self (X : End) : Repeat.act X X = 0 := by rw [act_def, sub_self, smul_zero]

attribute [local irreducible] kinetic potential

theorem kinetic_commutes (j : ℕ) (f g : R) :
    Repeat.act (density j kinetic f) (density j kinetic g) = 0 := by
  rw [density_smear, density_smear]
  apply smear_commute
  intro x y
  by_cases h : x = y
  · subst y
    exact act_self _
  apply wick_commute (fit_kinetic x) (fit_kinetic y)
  intro l m hl hm a ha b hb
  simp [symp, hl a ha, hm b hb, h]

theorem potential_commutes (j : ℕ) (f g : R) :
    Repeat.act (density j potential f) (density j potential g) = 0 := by
  rw [density_smear, density_smear]
  apply smear_commute
  intro x y
  apply wick_commute (fit_potential x (W.index_ge j)) (fit_potential y (W.index_ge j))
  intro l m hl hm a ha b hb
  simp [symp, hl.q a ha, hm.q b hb]

#print axioms density
#print axioms density_smear
#print axioms normal_split
#print axioms kinetic_commutes
#print axioms potential_commutes

end ADM.Split.Semi
