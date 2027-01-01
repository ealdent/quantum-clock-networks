import TorusConeUpperKey

/-! # A cutoff-independent upper estimate on every finite set of pure triples -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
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
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

open HJ.TensorCubic.Shell (pairBound pair_sum)
open HJ.Flow.DeSitter.Torus (siteK siteK_pos)
variable {p : ℝ}

theorem uniform_mass (r d : ℝ) (hd : 0 < d) (hp : 7 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset Site} {J : ℕ} (b : Frame), b.unit = d → Matched b r S →
    ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (A : Finset (Block S J)), (∀ μ ∈ A, Pure μ.val) →
    mass (power p) (column b ρ hc r) A ≤ C := by
  classical
  obtain ⟨D,hD,h⟩ := normalized r d hd
  let w := (p-1)/2
  have hw : 3 < w := by unfold w; linarith
  have hs := kernel_sum hw
  have hz : 0 ≤ ∑' x : Key, kernel w x := tsum_nonneg (fun x => (kernel_pos w x).le)
  refine ⟨D * (∑' x : Key, kernel w x) + 1,by positivity,?_⟩
  intro S J b hunit hmatch ρ c hc A ha
  choose i j k he hi hj using fun μ : ↥A => arrange (μ:=μ.val) (ha _ μ.property)
  let f (μ : ↥A) := key (i μ) (j μ) (k μ)
  have hinj : Function.Injective f := by
    intro μ ν e
    exact Subtype.ext (recover_key (he μ) (he ν) e)
  have hpt (μ : ↥A) :
      ‖column b ρ hc r μ.val‖^2 / power p μ.val ≤ D * kernel w (f μ) := by
    rw [power,energy_eq (he μ)]
    exact envelope hD hp (rate_pos _) (rate_pos _) (rate_pos _) (hi μ) (hj μ)
      (h b hunit hmatch ρ hc _ _ _ _ (he μ))
  rw [mass,← Finset.sum_attach]
  calc
    _ ≤ ∑ μ ∈ A.attach, D * kernel w (f μ) := Finset.sum_le_sum (fun μ _ => hpt μ)
    _ = D * ∑ x ∈ A.attach.image f, kernel w x := by rw [Finset.sum_image hinj.injOn,Finset.mul_sum]
    _ ≤ D * ∑' x : Key, kernel w x :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun x _ => (kernel_pos w x).le)) hD.le
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

#print axioms uniform_mass

end ADM.Quantum.TorusCone.Upper
