import EinsteinConeSites

/-! # Six independent integer offsets in the angular neighborhood -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000
open Flow.DeSitter.Torus
open TensorForm (Forward forward_ne Ray)

/-- Each leg supplies three independent offsets. -/
abbrev Grid (K : ℕ) := (I → Fin K) × (I → Fin K)

theorem grid_card (K : ℕ) : Fintype.card (Grid K) = K^6 := by
  unfold Grid I
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  ring

def perturb (n : ℕ) (p : LatticeTT.Lattice) {K : ℕ} (a : I → Fin K) :
    LatticeTT.Lattice := fun i => (n:ℤ) * p i + (a i).val

theorem perturb_injective (n : ℕ) (p : LatticeTT.Lattice) (K : ℕ) :
    Function.Injective (perturb n p (K := K)) := by
  intro a b e
  funext i
  apply Fin.ext
  have eq := congrFun e i
  simp only [perturb,add_right_inj,Int.ofNat_inj] at eq
  exact eq

def width (ε : ℝ) (n : ℕ) := ⌊(ε/2) * n⌋₊ + 1

theorem small {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) (p : LatticeTT.Lattice)
    (a : I → Fin (width ε n)) (i : I) :
    |(n:ℝ)⁻¹ * (perturb n p a i : ℝ) - (p i : ℝ)| < ε := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : ((a i).val:ℝ) ≤ (ε/2) * n :=
    (Nat.cast_le.mpr (show (a i).val ≤ ⌊(ε/2) * n⌋₊ from Nat.le_of_lt_succ (a i).isLt)).trans
      (Nat.floor_le (by positivity))
  have e : (n:ℝ)⁻¹ * (perturb n p a i : ℝ) - (p i : ℝ) = ((a i).val:ℝ) / n := by
    simp only [perturb,Int.cast_add,Int.cast_natCast,Int.cast_mul]
    field_simp
    ring
  rw [e,abs_of_nonneg (by positivity),div_lt_iff₀ hh]
  exact ha.trans_lt (mul_lt_mul_of_pos_right (by linarith) hh)

private theorem forward_pair {n : ℕ} (hn : 0 < n) {K : ℕ} (z : Grid K) :
    Forward (perturb n (k₁ 1) z.1) ∧ Forward (perturb n (k₂ 1) z.2) ∧
    Forward (perturb n (k₁ 1) z.1 + perturb n (k₂ 1) z.2) := by
  have h : 0 < (n:ℤ) := by exact_mod_cast hn
  constructor
  · left
    simp [perturb,k₁]
    omega
  constructor
  · simp only [Forward,perturb,k₂]
    norm_num
    omega
  · left
    simp [perturb,k₁,k₂]
    omega

/-- A full grid of supports at every positive integer scale. -/
theorem grid :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n →
      ∃ f : Grid (width ε n) → Triad,
        Function.Injective (fun z => (f z).support) ∧ ∀ z, Good n (f z) := by
  obtain ⟨ε,he,h⟩ := neighborhood
  refine ⟨ε,he,fun n hn => ?_⟩
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have exists_site (z : Grid (width ε n)) :
      ∃ g : Triad, g.a.1.val = perturb n (k₁ 1) z.1 ∧
        g.b.1.val = perturb n (k₂ 1) z.2 ∧ Good n g := by
    obtain ⟨ha,hb,hd⟩ := forward_pair hn z
    exact select hh ha hb hd (h _ _ _ (inv_pos.mpr hh) (small he hn _ z.1) (small he hn _ z.2))
  choose f h₁ h₂ good using exists_site
  refine ⟨f,?_,good⟩
  intro x y e
  obtain ⟨a,b⟩ := Good.recover (good x) (good y) e
  apply Prod.ext
  · apply perturb_injective n (k₁ 1)
    rw [← h₁,← h₁,a]
  · apply perturb_injective n (k₂ 1)
    rw [← h₂,← h₂,b]

#print axioms grid

end ADM.Quantum.HJ.TensorCubic.Shell
