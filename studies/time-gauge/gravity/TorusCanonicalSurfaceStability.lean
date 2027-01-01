import TorusCanonicalSurfaceManufacture

/-! # Explicit finite-table sensitivity of graph generators -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open scoped Classical
open Fock (WaveMode)

theorem entry_sub (A B : Fock.Mode → ℂ) (n : ℕ) (μ ν : Multiset WaveMode) :
    entry (A-B) n μ ν = entry A n μ ν - entry B n μ ν := by
  unfold entry
  split
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [entryTerm,Fock.Convention.packet,Pi.sub_apply,mul_sub,sub_mul,map_sub]
    abel
  simp

variable (P : Apparatus ρ w D) (h : ℝ) (n : ℕ)

theorem program_sub (A B : Fock.Mode → ℂ) :
    (program P n h (A-B)).val = (program P n h A).val - (program P n h B).val := by
  let L := D.labels (P.level h)
  let assembly := fun a : Fock.Mode → ℂ => ∑ μ : L, ∑ ν : L,
    entry a n μ.val ν.val • Stationary.bankLetter J (P.level h) L μ ν
  have hs : assembly (A-B) + assembly B = assembly A := by
    simp only [assembly,entry_sub,sub_smul,Finset.sum_sub_distrib,sub_add_cancel]
  apply eq_sub_iff_add_eq.mpr
  unfold program
  dsimp only
  rw [← Stationary.detector_add]
  exact congrArg (fun X => (Stationary.detector w X (P.degree h) (P.band h)).val) hs

def sensitivity : ℝ := Real.sqrt ((modes P h).card * (4*(n:ℝ)+2))

theorem sensitivity_nonneg : 0 ≤ sensitivity P h n := Real.sqrt_nonneg _

theorem table_bound {A : Table P h} {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ k, ‖A k‖ ≤ η) :
    ‖(program P n h (zeroExtend P h A)).val‖ ≤ sensitivity P h n * η := by
  rw [table_eq]
  refine (P.fixed_norm h _).trans ((Fock.Bounded.B_norm n (table_sum P h A)
    (table_zero P h A)).trans ?_)
  have hb : ∑' k, ‖zeroExtend P h A k‖ ^ 2 ≤ (modes P h).card * η ^ 2 := by
    rw [tsum_eq_sum (s:=modes P h) (fun k hk => by simp [zeroExtend,hk])]
    refine (Finset.sum_le_sum (g := fun _ => η ^ 2) (fun k hk => ?_)).trans_eq ?_
    · rw [zeroExtend,dif_pos hk]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha _) _
    rw [Finset.sum_const,nsmul_eq_mul]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (by positivity))).trans_eq ?_
  unfold sensitivity
  rw [show (modes P h).card * η ^ 2 * (4*(n:ℝ)+2) =
    (modes P h).card * (4*(n:ℝ)+2) * η ^ 2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hη]

theorem table_diff {A B : Table P h} {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ k, ‖A k - B k‖ ≤ η) :
    ‖(program P n h (zeroExtend P h A)).val - (program P n h (zeroExtend P h B)).val‖ ≤
      sensitivity P h n * η := by
  have he : zeroExtend P h A - zeroExtend P h B = zeroExtend P h (A-B) := by
    funext i
    simp only [Pi.sub_apply,zeroExtend]
    split <;> simp
  rw [← program_sub,he]
  exact table_bound P h n hη ha

#print axioms program_sub
#print axioms table_diff
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
