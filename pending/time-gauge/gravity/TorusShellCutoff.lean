import TorusShellConverse

/-! # The full logarithmic cutoff is finite and has a cubic counting bound -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open LatticeCharge (idx)

private def key (i : Site) : (I → ℤ) × Fin 2 := (i.1.val,i.2)

private theorem key_inj : Function.Injective key := by
  intro i j h
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

private def cube (n : ℝ) : Finset ((I → ℤ) × Fin 2) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(⌊n⌋₊:ℤ)) (⌊n⌋₊:ℤ)) ×ˢ Finset.univ

private theorem in_cube {i : Site} {n : ℝ} (hi : cost i ≤ n) : key i ∈ cube n := by
  refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_,
    Finset.mem_univ _⟩
  have hl : 0 ≤ LatticeAtlas.length (idx i 0) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk : |(i.1.val j:ℝ)| ≤ n := (LatticeAtlas.component_bound (idx i 0) j).trans
    ((le_add_of_nonneg_left hl).trans hi)
  have hu : (i.1.val j).natAbs ≤ ⌊n⌋₊ := Nat.le_floor (by simpa using hk)
  change -(⌊n⌋₊:ℤ) ≤ i.1.val j ∧ i.1.val j ≤ (⌊n⌋₊:ℤ)
  omega

def cutoff (n : ℝ) : Finset Site := (Finset.preimage (cube n) key key_inj.injOn).filter
  (fun i => cost i ≤ n)

@[simp] theorem mem_cutoff {n : ℝ} {i : Site} : i ∈ cutoff n ↔ cost i ≤ n := by
  simp only [cutoff,Finset.mem_filter,Finset.mem_preimage]
  exact ⟨fun h => h.2,fun h => ⟨in_cube h,h⟩⟩

theorem cutoff_eq (n : ℝ) : (cutoff n : Set Site) = retained n := by
  ext
  exact mem_cutoff

theorem count_le {n : ℝ} (hn : 0 ≤ n) : ((cutoff n).card:ℝ) ≤ 16 * (2+n)^3 := by
  have hu : (cutoff n).card ≤ (cube n).card :=
    Finset.card_le_card_of_injOn key (fun _ hi => in_cube (mem_cutoff.mp hi)) key_inj.injOn
  have he : (cube n).card = (2 * ⌊n⌋₊ + 1)^3 * 2 := by
    have hi : ((⌊n⌋₊:ℤ) + 1 + (⌊n⌋₊:ℤ)).toNat = 2 * ⌊n⌋₊ + 1 := by omega
    simp [cube,Fintype.card_piFinset,Int.card_Icc,hi,I]
  rw [he] at hu
  have hv : (2 * (⌊n⌋₊:ℝ) + 1)^3 * 2 ≤ (2 * (2+n))^3 * 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hn]) 3)
      zero_le_two
  exact (show ((cutoff n).card:ℝ) ≤ (2 * (⌊n⌋₊:ℝ) + 1)^3 * 2 from
    by exact_mod_cast hu).trans (hv.trans_eq (by ring))

theorem count_outer {n : ℝ} (hn : 512 ≤ n) :
    2+n ≤ ((⌊n/8⌋₊ ^ 2 : ℕ):ℝ) := by
  rw [Nat.cast_pow]
  have hh : n/16 ≤ (⌊n/8⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (n/8)]
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith) hh 2)
  nlinarith [mul_nonneg (by linarith : 0 ≤ n) (by linarith : 0 ≤ n-512)]

#print axioms count_le
#print axioms count_outer

end ADM.Quantum.AntiWick.Infinite.Shell
