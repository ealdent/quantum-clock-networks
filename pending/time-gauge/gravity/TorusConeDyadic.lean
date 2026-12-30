import TorusConeMass

/-! # Disjoint dyadic triangle bands and normalized aligned wave tests -/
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

open TorusForm (sq read aligned_unit)

/-- The union contains no repeated physical states between successive bands. -/
def cutoff (he : 0 < ε) (h : Cone ε) (K : ℕ) : Finset Site :=
  (Finset.range K).biUnion fun n => gridSites he h (n:=2^n) (by positivity)

theorem cutoff_succ (he : 0 < ε) (h : Cone ε) (K : ℕ) :
    cutoff he h (K+1) = gridSites he h (n:=2^K) (by positivity) ∪ cutoff he h K := by
  classical
  rw [cutoff,Finset.range_add_one,Finset.biUnion_insert]
  rfl

theorem dyadic_mass (he : 0 < ε) (h : Cone ε) {K : ℕ} (hs : cutoff he h K ⊆ S)
    (hJ : 3 ≤ J) (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (hw : Matched b r S)
    {p : ℝ} (hp : p ≤ 7) :
    ∃ A : Finset (Block S J), (∀ i ∈ A, Pure i.val ∧ energy i.val < 10*(2:ℝ)^K) ∧
      (K:ℝ) * perBand ε r b.unit ≤ mass (power p) (column b ρ hc r) A := by
  classical
  induction K with
  | zero => exact ⟨∅,by simp,by simp [mass]⟩
  | succ K ih =>
    rw [cutoff_succ,Finset.union_subset_iff] at hs
    obtain ⟨A,ha,ma⟩ := ih hs.2
    obtain ⟨B,hb,mb⟩ := band_mass he h (n:=2^K) (by positivity) hs.1 hJ b ρ hc hw hp
    push_cast at hb
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun i ia ib =>
      ((ha i ia).2.not_ge (hb i ib).2.1)
    have hd : 0 < (2:ℝ)^K := by positivity
    refine ⟨A ∪ B,?_,?_⟩
    · intro i hi
      rw [pow_succ]
      rcases Finset.mem_union.mp hi with ia|ib
      · exact ⟨(ha i ia).1,by linarith [(ha i ia).2]⟩
      · exact ⟨(hb i ib).1,by linarith [(hb i ib).2.2]⟩
    · rw [Nat.cast_succ,add_mul,one_mul,mass,Finset.sum_union dis]
      exact add_le_add ma mb

/-- An arbitrarily large vacuum transition, at unit squared norm using
the energy weight E^p, supported on exactly three nonzero wave quanta. -/
theorem seventh_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ S₀ : Finset Site, ∀ {S : Finset Site}, S₀ ⊆ S → ∀ {J : ℕ}, 3 ≤ J →
      ∀ (b : ScaleTT.Frame), b.unit = unit → Matched b r S →
      ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (p : ℝ), p ≤ 7 →
      ∃ x : Block S J → ℂ, sq (power p) x = 1 ∧
        (∀ i, x i ≠ 0 → Pure i.val) ∧ B < (read (column b ρ hc r) x).re := by
  classical
  obtain ⟨ε,he,h⟩ := cone_exists
  have hd := perBand_pos he r unit hu
  obtain ⟨K,hK⟩ := exists_nat_gt (B^2 / perBand ε r unit)
  refine ⟨cutoff he h K,?_⟩
  intro S hs J hJ b hunit hw ρ c hc p hp
  obtain ⟨A,ha,ma⟩ := dyadic_mass he h hs hJ b ρ hc hw hp
  rw [hunit] at ma
  have hl := ((div_lt_iff₀ hd).mp hK).trans_le ma
  obtain ⟨x,hx,hz,hr⟩ := aligned_unit _ _ A (power_pos p) ((sq_nonneg _).trans_lt hl)
  refine ⟨x,hz,fun i hi => (ha i (by by_contra h0; exact hi (hx _ h0))).1,?_⟩
  rw [hr,Complex.ofReal_re]
  exact (le_abs_self B).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hl)

#print axioms dyadic_mass
#print axioms seventh_unbounded

end ADM.Quantum.TorusCone
