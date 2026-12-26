import Formal.ClockSelectorLeakage

/-!
Separate the allowed path from every other string. Each
forbidden amplitude is charged to at least one adjacent pair.
The leakage estimate controls all states outside the string space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (u : ArraySpace m Y → ℂ)

def track (m : ℕ) : Family (Cut m) (ArraySpace m Y) where
  vec k := string C (before k)
  orth i j := by rw [string_dot]; simp only [front_inj.eq_iff]

def path (a : Cut m → ℂ) := expand (track C m).vec a
def profile := (track C m).coefficients u
def defects := ∑ i, ∑ j, (forbid C i j).cost u
def restCost := (∑ i, (leakage C i).cost u) + defects C u

theorem track_unit (a : Cut m → ℂ) : weight (path C a) = weight a := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,path,Family.coordinates]

theorem read_path (a : Cut m → ℂ) : profile C (path C a) = a :=
  funext fun _ => Family.component ..

theorem one_entry (f : Fin m → Fin m → ℂ) (i j : Fin m) :
    Complex.normSq (f i j) ≤ ∑ r, ∑ t, Complex.normSq (f r t) := by
  have aux (r : Fin m) : 0 ≤ ∑ t, Complex.normSq (f r t) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact (single_le_sum (f:=fun t => Complex.normSq (f i t))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun r => ∑ t, Complex.normSq (f r t)) (fun r _ => aux r) (mem_univ i))

theorem defect_charge (a : Bits m) (ne : a ∉ univ.image (before (m:=m))) :
    Complex.normSq (dot (string C a) u) ≤
    ∑ i, ∑ j, Complex.normSq (dot (string C a) ((forbid C i j).act u)) := by
  have e : ∃ i j, Fault a i j := by
    by_contra! h
    obtain ⟨k,rfl⟩ := front a h
    exact ne (mem_image_of_mem _ (mem_univ k))
  obtain ⟨i,j,p⟩ := e
  have b := one_entry (fun r t => dot (string C a) ((forbid C r t).act u)) i j
  rw [forbidden_component C i a j p u] at b
  exact b

theorem string_bound :
    weight ((basis C m).coefficients u) ≤ weight (profile C u) + defects C u := by
  let good := univ.image (before (m:=m))
  let bad := univ \ good
  let coeff := fun (v : ArraySpace m Y → ℂ) (a : Bits m) => Complex.normSq (dot (string C a) v)
  have k : ∑ a ∈ good, coeff u a = weight (profile C u) := by
    unfold good
    rw [sum_image (fun _ _ _ _ h => front_inj h)]
    rfl
  change (∑ a, coeff u a) ≤ _
  rw [← sum_add_sum_compl good, k]
  apply add_le_add le_rfl
  change (∑ a ∈ bad, coeff u a) ≤ _
  refine (sum_le_sum (s:=bad) (f:=coeff u)
    fun a p => defect_charge C u a (mem_sdiff.mp p).2).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ bad)
    (fun _ _ _ => Complex.normSq_nonneg _)).trans ((basis C m).bessel _)

theorem away :
    weight u ≤ weight (profile C u) + restCost C u := by
  unfold restCost
  linarith only [ambient C u,string_bound C u]

theorem rest_nonneg : 0 ≤ restCost C u :=
  add_nonneg (sum_nonneg fun _ _ => Test.nonneg ..)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Test.nonneg ..)

end ClockNetwork.Selection
