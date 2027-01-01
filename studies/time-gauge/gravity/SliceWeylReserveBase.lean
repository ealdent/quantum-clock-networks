import SliceWeylFock

/-! # A six-graviton reserve in a momentum shell beyond the source -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- Largest absolute component of a physical momentum. -/
def width (P : Momentum) : ℕ := Finset.univ.sup fun i => (P i).natAbs

theorem component_le (P : Momentum) (i : Fin 3) : (P i).natAbs ≤ width P :=
  Finset.le_sup (f := fun i => (P i).natAbs) (Finset.mem_univ i)

theorem width_le {P : Momentum} {L : ℕ} (h : ∀ i, (P i).natAbs ≤ L) : width P ≤ L :=
  Finset.sup_le (fun i _ => h i)

theorem width_zero : width 0 = 0 := Nat.eq_zero_of_le_zero (width_le fun _ => by simp)

/-- Measure the decoded wave label, never the arbitrary enumeration index. -/
def depth (μ : Occ) : ℕ := μ.toFinset.sup fun k => width (code.symm k).1

theorem width_le_depth {μ : Occ} {k : Momentum} (hk : k ∈ μ) :
    width (code.symm k).1 ≤ depth μ :=
  Finset.le_sup (f := fun k => width (code.symm k).1) (Multiset.mem_toFinset.mpr hk)

theorem depth_le {μ : Occ} {L : ℕ}
    (h : ∀ k ∈ μ, width (code.symm k).1 ≤ L) : depth μ ≤ L :=
  Finset.sup_le (fun k hk => h k (Multiset.mem_toFinset.mp hk))

def size (μ : Occ) : ℕ := max (width (charge μ)) (depth μ)

def level (R : ℕ) (μ : Occ) : ℕ := max R (size μ + 1)

theorem size_lt (R : ℕ) (μ : Occ) : size μ < level R μ :=
  Nat.lt_succ_self _ |>.trans_le (le_max_right _ _)

theorem level_pos (R : ℕ) (μ : Occ) : 0 < level R μ :=
  Nat.zero_le _ |>.trans_lt (size_lt R μ)

theorem source_lt (R : ℕ) {μ : Occ} {k : Momentum} (hk : k ∈ μ) :
    width (code.symm k).1 < level R μ :=
  (width_le_depth hk).trans_lt ((le_max_right _ _).trans_lt (size_lt R μ))

theorem charge_lt (R : ℕ) (μ : Occ) (i : Fin 3) :
    (charge μ i).natAbs < level R μ :=
  (component_le _ _).trans_lt ((le_max_left _ _).trans_lt (size_lt R μ))

/-- The first member of each pair lies along the cyclically next axis. -/
def forward (L : ℕ) (i : Fin 3) : Momentum := Pi.single (i+1) (L:ℤ)

/-- Its partner cancels this large momentum and the ith charge component. -/
def backward (L : ℕ) (i : Fin 3) (n : ℤ) : Momentum :=
  -forward L i - Pi.single i n

theorem next_ne (i : Fin 3) : i+1 ≠ i := by decide +revert

theorem width_forward (L : ℕ) (i : Fin 3) : width (forward L i) = L := by
  apply le_antisymm
  · apply width_le
    intro j
    by_cases he : j = i+1
    · subst j; simp [forward]
    · simp [forward,Pi.single_eq_of_ne he]
  · simpa [forward] using component_le (forward L i) (i+1)

theorem width_backward {L : ℕ} (i : Fin 3) {n : ℤ} (hn : n.natAbs ≤ L) :
    width (backward L i n) = L := by
  apply le_antisymm
  · apply width_le
    intro j
    by_cases he : j = i+1
    · subst j; simp [backward,forward]
    · by_cases hj : j = i
      · subst j; simpa [backward,forward,Pi.single_eq_of_ne he] using hn
      · simp [backward,forward,Pi.single_eq_of_ne he,Pi.single_eq_of_ne hj]
  · simpa [backward,forward,Pi.single_eq_of_ne (next_ne i)] using
      component_le (backward L i n) (i+1)

/-- Both occupations use polarization zero. The original polarizations are untouched. -/
def pair (L : ℕ) (i : Fin 3) (n : ℤ) : Occ :=
  {code (forward L i,0)} + {code (backward L i n,0)}

def reserve (L : ℕ) (P : Momentum) : Occ := ∑ i, pair L i (P i)

def encode (R : ℕ) (μ : Occ) : Occ := μ + reserve (level R μ) (charge μ)

def decode (ν : Occ) : Occ := ν.filter fun k => width (code.symm k).1 < depth ν

def bill (R : ℕ) (P : Momentum) : ℝ :=
  ∑ i, (Real.sqrt ((R:ℝ)^2 + (P i:ℝ)^2) - R)

#print axioms source_lt
#print axioms charge_lt
#print axioms width_backward
end ADM.Slice.Tidal.Fock.Reserve
