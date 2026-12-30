import ModularTime.CliffParallel

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I : Type*} {R : I → Op H} {C : I → I → ℝ} {g : H}
  {n : ℕ} [Module.Finite ℂ (firstSpace R g)]

theorem raise (a : ∀ i, Bit (R i)) (e : g≠0)
    (r : Module.finrank ℂ (firstSpace R g) ≤ n+2) (u : AlgebraOn R g C n) :
    AlgebraOn R g C (n+1) := by
  intro i j
  by_cases y : ∃ z : ℂ, z • R i g=R j g
  · obtain ⟨z,p⟩ := y
    exact raise_parallel a e u p
  have h : i≠j := fun w => y ⟨1,by rw [w,one_smul]⟩
  have t : R i g ≠ 0 := fun b => e (by rw [← (a i).inv g,b,map_zero])
  exact raise_pair a r u h ((linearIndepOn_pair_iff _ h t).mpr (not_exists.mp y))

theorem propagate (a : ∀ i, Bit (R i)) (e : g≠0)
    (r : Module.finrank ℂ (firstSpace R g) ≤ n+2) (u : AlgebraOn R g C n) :
    ∀ j, AlgebraOn R g C j := by
  intro j
  induction j with
  | zero => exact fun i k x h => u i k x (mono (Nat.zero_le _) h)
  | succ j ih =>
    rcases le_or_gt (j+1) n with z|z
    · exact fun i k x h => u i k x (mono z h)
    exact raise a e (r.trans (by omega)) ih

/-- Finite cutoff for all binary joint laws. Only the complex span of
the first reflections is bounded. The alphabet, ambient dimension,
dependences between labels and stationarity are unrestricted. -/
theorem certify (a : ∀ i, Bit (R i)) (unit : ‖g‖=1)
    (sym : ∀ i j, C i j = C j i) (other : ∀ i, ∃ k, R k = -R i ∧ ∀ j, C k j = -C i j)
    (r : Module.finrank ℂ (firstSpace R g) ≤ n+2)
    (ok : ∀ l, List.length l ≤ n+3 → ‖branch R g l‖^2 = record C l)
    (l : List I) : ‖branch R g l‖^2 = record C l := by
  have base : AlgebraOn R g C n := truncated a sym other ok
  have e : g ≠ 0 := fun b => by simp [b] at unit
  apply entire a unit _ (propagate a e r base)
  intro i
  simpa only [branch,record] using ok [i] (by simp)

end ModularTime.Clifford

