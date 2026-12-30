import ModularTime.LatticeLeg

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

variable {n D m r : ℕ} {F q t : ℝ}

/-- Coordinates of a calibration test on the finite ladder. The old and
new interior arrays agree off the modified cells. The other amplitude is
the atom leg. The budget in the distant slot is in true coordinates. -/
structure Probe (n D m r : ℕ) (q F : ℝ) where
  u : Chain n → ℂ
  z : ℂ
  w : ℂ
  x : Pair
  y : Pair
  l : Space n D m
  l' : Space n D m
  split : Expansion (ceiling n D m) r x
  da : (∑ i, ‖u i‖^2) + ‖z‖^2 + ‖w‖^2 ≤ 2
  moment : (D:ℝ)^q*‖w‖^2 ≤ 2*F
  matches_slots : ∀ hd : 4 < D, Endpoints n m hd u z w l l'
  off : ∀ i : Fin (2*ceiling n D m + 1), i.val ∉ sites n D m → l' i = l i
  supported : changes (ceiling n D m) (sites n D m) x y
  size_x : mass (ceiling n D m) (y-x) ≤ 4
  bound_l : ‖l‖ ≤ 1
  bound_l' : ‖l'‖ ≤ 1
  bound_j : ‖main (ceiling n D m) (mesh n m) x‖ ≤ 1
  normed : ‖l' + main (ceiling n D m) (mesh n m) y‖ ≤ 1

def Probe.gap (f : Probe n D m r q F) :=
  |‖f.l'+main (ceiling n D m) (mesh n m) f.y‖^2 -
    ‖f.l+main (ceiling n D m) (mesh n m) f.x‖^2|

theorem fidelity (hr : 1 ≤ r) (ht : 0 < t) (c : Small n D m F q r t)
    (f : Probe n D m r q F) : f.gap ≤ 13*t := by
  have v := c.steps
  have w := c.refine
  have p : 0 < mesh n m := by unfold mesh;positivity
  have s : ((sites n D m).card : ℝ) ≤ 2*(n:ℝ)+2 := by
    exact_mod_cast cardinality n D m
  have j := mul_le_mul_of_nonneg_right s p.le
  have b := span c.high v w
  refine c.undetected ht f.da f.moment (calibration v w f.off (f.matches_slots c.high)) f.normed
    f.bound_l' f.bound_j ?_ ?_
  · have k : (sites n D m).card * mesh n m ≤ r * length n m :=
      j.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
    exact (total p b (geometry c.high) f.supported f.size_x).trans
      (mul_le_mul_of_nonneg_left k (by norm_num))
  have a : ‖f.l'-f.l‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [f.bound_l,f.bound_l'])
  refine (tail_cross f.split p b (geometry c.high) (f.l'-f.l) a ?_).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j (by positivity)) (by norm_num))
  exact fun i hi => by simp [f.off i hi]

/-- One finite choice works for every test in the declared class and
also places the predicted states in orthogonal slots. -/
theorem separate (hq : 0 < q) (hf : 0 < F) (hr : 1 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ n D m : ℕ, 0 < n ∧ 4 < D ∧ 0 < m ∧
      (∀ f : Probe n D m r q F, f.gap ≤ ε) ∧
      ‖tick (2+mesh n m) • (1:ℂ)‖ = 1 ∧ (evolved (mesh n m) (1:ℂ)).1 = 0 ∧
      ‖(evolved (mesh n m) (1:ℂ)).2‖ = 1 := by
  have u : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have t : 0 < ε/13 := by positivity
  obtain ⟨n,D,m,h⟩ := parameters hf hq u t
  exact ⟨n,D,m,h.steps,h.high,h.refine,
    fun f => (fidelity hr t h f).trans_eq (by ring),perfect _ _ (norm_one (α := ℂ))⟩

end Lattice
end ModularTime.Comparison.Probing
end
