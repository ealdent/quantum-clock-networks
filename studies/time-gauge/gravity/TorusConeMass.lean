import TorusConeGrid

/-! # The critical seventh power and positive mass on every dyadic band -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
variable {S : Finset Site} {c r L : ℝ} {J : ℕ}

open HJ.TensorCubic.Shell (Grid width grid_card small perturb perturb_injective)
variable {ε : ℝ} {n : ℕ}

def perBand (ε r unit : ℝ) := (ε/2)^6 * growth r unit / 15^7

theorem perBand_pos (he : 0 < ε) (r unit : ℝ) (hu : 0 < unit) :
    0 < perBand ε r unit := by
  have hh := growth_pos r unit hu
  unfold perBand
  positivity

private theorem band_count (he : 0 < ε) (hn : 0 < n) (r unit : ℝ) (hu : 0 < unit) :
    perBand ε r unit ≤ ∑ _g : Grid (width ε n), growth r unit * n / (15*(n:ℝ))^7 := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg := growth_pos r unit hu
  have hw : (ε/2) * n ≤ (width ε n:ℝ) := by
    rw [width,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  rw [Finset.sum_const,Finset.card_univ,grid_card,nsmul_eq_mul,Nat.cast_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hw 6) (by positivity))
  unfold perBand
  field_simp

theorem energy_power {p : ℝ} (hp : p ≤ 7) (i : Block S J) {R : ℝ}
    (hh : energy i.val ≤ R) : power p i ≤ R^7 := by
  have hg := energy_ge i.val
  refine (Real.rpow_le_rpow_of_exponent_le hg hp).trans ?_
  rw [show (7:ℝ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ (zero_le_one.trans hg) hh _

theorem band_mass (he : 0 < ε) (H : Cone ε) (hn : 0 < n) (hs : gridSites he H hn ⊆ S)
    (hJ : 3 ≤ J) (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (hw : Matched b r S)
    {p : ℝ} (hp : p ≤ 7) :
    ∃ A : Finset (Block S J), (∀ i ∈ A, Pure i.val ∧ 10*n ≤ energy i.val ∧ energy i.val < 15*n) ∧
      perBand ε r b.unit ≤ mass (power p) (column b ρ hc r) A := by
  classical
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨f,hi,hf⟩ := select he H hn hs hJ b ρ hc hw
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro i h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hf j).1.pure,(hf j).1.band hh⟩
  · rw [mass,Finset.sum_image hi.injOn]
    refine (band_count he hn r b.unit b.positive).trans (Finset.sum_le_sum ?_)
    intro j _
    exact div_le_div₀ (sq_nonneg _) (hf j).2 (power_pos p _)
      (energy_power hp _ (((hf j).1.band hh).2.le))

#print axioms band_mass

end ADM.Quantum.TorusCone
