import TorusFormShell

/-! # Summing physical mode amplitudes on genuinely distinct occupations -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {S T : Finset Site} {N L n m : ℕ} {c : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (r : ℝ)

theorem shell_entry (hL : 3 ≤ L) (hs : shell n ⊆ S) :
    ∃ i : Block S L, OnShell n i.val ∧
      widthConstant r b.unit * ((n:ℝ)+1) ≤ ‖column b ρ hc r i‖^2 := by
  let u := Classical.choice (LatticeChart.chart_exists S r hc)
  obtain ⟨μ,hm,hμ,he⟩ := ScaleTT.width_obstruction (Nat.succ_pos n) hs b u u.near.self_of_nhds
  rw [← pure_wave b ρ hc,Nat.cast_succ] at he
  have hh := widthConstant_pos r b.positive
  have hp : 0 < ‖(model b ρ hc S).H r (wave μ) 0‖^2 := lt_of_lt_of_le (by positivity) he
  have hn : (model b ρ hc S).H r (wave μ) 0 ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hq : momentum (wave μ) = 0 :=
    (global_sector b ρ hc S r _ _ hn).trans momentum_zero
  have hm' : (wave μ).card = 2 ∨ (wave μ).card = 3 := by simpa using hm
  refine ⟨⟨wave μ,neutral_mem _ |>.mpr ⟨by omega,hq⟩⟩,⟨hm',?_⟩,he⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
  exact ⟨j,rfl,hμ j hj⟩

/-- The estimate needs only an upper bound on the weights of the selected
two- and three-particle shells. A different weight may be used at each cutoff. -/
def Dominated (D : ℕ → ℝ) (W : Block S L → ℝ) : Prop :=
  ∀ n i, OnShell n i.val → W i ≤ D n

def testCost (D : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ((n:ℝ)+1) / D n

theorem shell_mass (hL : 3 ≤ L) (hs : bands N ⊆ S)
    {D : ℕ → ℝ} {W : Block S L → ℝ} (hw : ∀ i, 0 < W i) (hd : Dominated D W) :
    ∃ A : Finset (Block S L), (∀ i ∈ A, (∃ n < N, OnShell n i.val) ∧ column b ρ hc r i ≠ 0) ∧
      widthConstant r b.unit * testCost D N ≤ mass W (column b ρ hc r) A := by
  classical
  choose p hp hb using fun n : Fin N =>
    shell_entry b ρ hc r hL (shell_subset hs n)
  have hi : Function.Injective p := by
    intro i j he
    have hm := hp i
    rw [he] at hm
    exact Fin.ext (hm.unique (hp j))
  have hwc := widthConstant_pos r b.positive
  refine ⟨Finset.univ.image p,?_,?_⟩
  · intro i h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨⟨j.val,j.isLt,hp j⟩,?_⟩
    have hv := hb j
    intro h0
    rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hv
    exact (not_lt_of_ge hv) (by positivity)
  · rw [mass,Finset.sum_image hi.injOn,testCost,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_div_assoc]
    have he := hd _ _ (hp j)
    exact div_le_div₀ (sq_nonneg _) (hb j) (hw _) he

/-- A normalized superposition with exact phase alignment on the chosen bands. -/
theorem shell_unit (hL : 3 ≤ L) (hs : bands N ⊆ S)
    {D : ℕ → ℝ} {W : Block S L → ℝ} (hw : ∀ i, 0 < W i) (hd : Dominated D W)
    {B : ℝ} (hB : B^2 < widthConstant r b.unit * testCost D N) :
    ∃ x : Block S L → ℂ, sq W x = 1 ∧
      (∀ i, x i ≠ 0 → (∃ n < N, OnShell n i.val) ∧ column b ρ hc r i ≠ 0) ∧
      B < (read (column b ρ hc r) x).re := by
  classical
  obtain ⟨A,ha,hb⟩ := shell_mass b ρ hc r hL hs hw hd
  have hl := hB.trans_le hb
  obtain ⟨x,hx,hz,hr⟩ := aligned_unit W (column b ρ hc r) A hw ((sq_nonneg _).trans_lt hl)
  refine ⟨x,hz,fun i hi => ha i (by by_contra h; exact hi (hx _ h)),?_⟩
  rw [hr,Complex.ofReal_re]
  exact (le_abs_self B).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hl)

#print axioms shell_entry
#print axioms shell_mass
#print axioms shell_unit

end ADM.Quantum.TorusForm
