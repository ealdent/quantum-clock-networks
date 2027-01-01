import ClockFlow.MixWalk

/-! The walks of any given signed count determine exactly
one displacement. A net-one loop on a connected support is equivalent
to full control. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

theorem outward (r : Reversible U) (i : I) (n : ℕ) :
    ∃ j, Walk U i j n := by
  induction n with
  | zero => exact ⟨i,by simpa using Walk.stay (U:=U) i⟩
  | succ n ih =>
    obtain ⟨j,w⟩ := ih
    obtain ⟨k,p⟩ := live r j
    exact ⟨k,by simpa using w.append (.go p)⟩

theorem inward (r : Reversible U) (i : I) (n : ℕ) :
    ∃ j, Walk U j i n := by
  induction n with
  | zero => exact ⟨i,by simpa using Walk.stay (U:=U) i⟩
  | succ n ih =>
    obtain ⟨j,w⟩ := ih
    obtain ⟨k,p⟩ := live (rev_adjoint r) j
    have a : U j k ≠ 0 := by simpa using p
    exact ⟨k,by simpa [add_comm] using (Walk.go a).append w⟩

theorem lift_walk (r : Reversible U) (i : I) (n : ℤ) : ∃ j, Walk U i j n := by
  cases n with
  | ofNat n => exact outward r i n
  | negSucc n =>
    obtain ⟨j,w⟩ := inward r i (n+1)
    exact ⟨j,w.turn⟩

theorem walk_iff (r : Reversible U) :
    Walk U i j n ↔ (tick r ^ n) (read r i) = read r j := by
  refine ⟨count r,?_⟩
  intro h
  obtain ⟨k,v⟩ := lift_walk r i n
  have a := (zero_count r).mp (same.mp ((count r v).symm.trans h))
  simpa using v.append a

theorem orbit_iff (r : Reversible U) :
    joined U i j ↔ (tick r).SameCycle (read r i) (read r j) :=
  exists_congr fun _ => walk_iff r

theorem one_loop (r : Reversible U) (c : connected U) (i : I) :
    (∀ V, Reversible V → Made (single r) V) ↔ Walk U i i 1 := by
  rw [universal,walk_iff r,zpow_one]
  constructor
  · intro h
    obtain ⟨j,e⟩ := live r i
    exact (predict (step r) e).trans (same.mpr (h j i))
  intro h j k
  exact same.mp ((((orbit_iff r).mp (c i j)).eq_of_left h).symm.trans
    (((orbit_iff r).mp (c i k)).eq_of_left h))

theorem one_orbit (r : Reversible U) :
    connected U ↔ ∀ x y, (tick r).SameCycle x y := by
  constructor
  · intro h x y
    obtain ⟨i,rfl⟩ := every (single r) x
    obtain ⟨j,rfl⟩ := every (single r) y
    exact (orbit_iff r).mp (h i j)
  exact fun h i j => (orbit_iff r).mpr (h _ _)

end ClockFlow.Mixing
