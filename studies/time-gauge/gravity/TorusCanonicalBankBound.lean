import TorusCanonicalBankBase

/-! # One uniform stationary estimate on a whole bounded radiative bank -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {a s c ε : ℝ} {u : Atlas s c}
  {A : Finset Site} {K : Set ↥neutral}
variable (ρ : TorusQuantum.Width) (w : Window u a)

variable (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))

theorem bank_sum_le (F : instruments →ₗ[ℂ] ↥neutral) {δ C : ℝ}
    (hf : ∀ i j, ‖F (bankLetter J R L i j)‖ ≤ δ)
    (B : Fock.Space →L[ℂ] Fock.Space) (hb : ‖B‖ ≤ C) :
    ‖F (carrierOp J R L B)‖ ≤ ((L.card : ℝ)^2 * |C|) * δ := by
  rw [carrierOp_letters]
  simp only [map_sum,map_smul]
  calc
    _ ≤ ∑ _i : L, ∑ _j : L, |C| * δ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_smul]
      exact mul_le_mul ((entry_le B i.val j.val).trans (hb.trans (le_abs_self C)))
        (hf i j) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]; ring

/-- First fix the finite labels and the carrier. The two internal apparatus
sizes and the subsequent Planck threshold then work for every operation
in the indicated operator ball, even if chosen after the parameters. -/
theorem bank_bound (C : ℝ) (hs : carrierSites J R L ⊆ A) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, Disjoint A (Pair.band m) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ x ∈ K, ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ C →
        ‖actual ρ w β h n m (carrierOp J R L B) t (dial s c A 0 x) -
          dial s c A 0 (free s c (carrierOp J R L B) t x)‖ < ε := by
  let M := (L.card : ℝ)^2 * |C|
  let δ := ε / (M+1)
  have hm : 0 ≤ M := by unfold M; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have he' : M * δ < ε := by
    calc
      _ < (M+1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hd
      _ = ε := mul_div_cancel₀ _ (by positivity : M+1 ≠ 0)
  have h1 (p : L × L) := one ρ w (P:=bankLetter J R L p.1 p.2)
    ((bankLetter_supported J R L p.1 p.2).mono hs) (bankLetter_norm J R L _ _).le hK hd
  filter_upwards [eventually_all.mpr h1] with n hn
  filter_upwards [eventually_all.mpr hn,Pointer.far A] with m hmat hsep
  refine ⟨hsep.1,?_⟩
  filter_upwards [eventually_all.mpr hmat] with h hh β hβ x hx t B hb
  exact (bank_sum_le J R L (bankError ρ w A β h n m x t)
    (fun i j => (hh (i,j) β hβ x hx t).le) B hb).trans_lt he'

theorem bank_one (hs : carrierSites J R L ⊆ A) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, Disjoint A (Pair.band m) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ x ∈ K, ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ 1 →
        ‖actual ρ w β h n m (carrierOp J R L B) t (dial s c A 0 x) -
          dial s c A 0 (free s c (carrierOp J R L B) t x)‖ < ε :=
  bank_bound ρ w J R L 1 hs hK he

#print axioms bank_sum_le
#print axioms bank_bound
#print axioms bank_one

end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
