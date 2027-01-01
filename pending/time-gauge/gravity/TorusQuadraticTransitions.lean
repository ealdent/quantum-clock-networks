import TorusQuadraticExperiment
import TorusQuadraticLetters

/-! # Count-controlled transitions and finite sequences on the neutral lattice. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

open AntiWick (basis basis_left)
open AntiWick.Infinite (momentum ket ket_unit AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)

theorem cap_ket {μ : AllOcc} {N : ℕ} (hμ : momentum μ = 0) (hn : μ.card ≤ N) :
    ParticleCap (ket μ hμ).val N := by
  classical
  intro κ hk
  by_cases he : κ = μ
  · rwa [he]
  exact False.elim (hk (by
    change basis AllMode μ κ = 0
    rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg he]))

theorem transition (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b : ScaleTT.Frame, Pair.Matched s b →
      let f := atPlanck b h
      ∀ S : Finset Site, ∀ μ ν : AllOcc, μ.card ≤ N → ν.card ≤ N →
      ∀ (ha : Inside S μ) (hb : Inside S ν) (hμ : momentum μ = 0) (hν : momentum ν = 0),
      ∀ t, |t| ≤ a →
      ‖pull (clockU f ρ w) (adapt f ρ w S t (letter ha hb hμ hν)) t t
        (ket ν hν) - ket μ hμ‖ < ε := by
  filter_upwards [active_experiment ρ w (N := fun _ => N) (budget_limit N) he]
    with h hh b hm f S μ ν hm' hn' ha hb hμ hν t ht
  have hf := hh b hm S _ (letter_supported ha hb hμ hν) (letter_norm ha hb hμ hν).le
    _ (ket_unit ν hν).le (cap_ket hν hn') (by rw [letter_ket];exact cap_ket hμ hm') t ht
  rwa [letter_ket] at hf

/-- Successive insertions need no bound on the actual intermediate states.
Only the comparison trajectory must stay below the particle ceiling. -/
theorem successive {N : ℝ → ℕ}
    (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b : ScaleTT.Frame, Pair.Matched s b →
      let f := atPlanck b h
      ∀ (n : ℕ) (S : ℕ → Finset Site) (P : ℕ → End) (t : ℕ → ℝ) (x y : ℕ → ↥neutral),
      (∀ j ≤ n, ‖y j‖ ≤ 1 ∧ ParticleCap (y j).val (N h)) →
      (∀ j < n, Supported (S j) (P j) ∧ ‖P j‖ ≤ 1 ∧ |t j| ≤ a ∧
        x (j+1) = pull (clockU f ρ w) (P j) (t j) (t j) (x j)) →
      ‖x n - y n‖ ≤ ‖x 0 - y 0‖ +
        ∑ j ∈ Finset.range n,
          (‖pull (localU f ρ w (S j)) (P j) (t j) (t j) (y j) - y (j+1)‖ + ε) := by
  filter_upwards [experiment ρ w hn he] with h hh b hm f n S P t x y hy hx
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hp,hb,ht,heq⟩ := hx n (Nat.lt_succ_self _)
    have hi := ih (fun j hj => hy j (Nat.le_succ_of_le hj))
      (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    obtain ⟨hx',hx''⟩ := hy n (Nat.le_succ n)
    obtain ⟨hy',hy''⟩ := hy (n+1) le_rfl
    have hq := (hh b hm _ _ hp hb _ _ hx' hy' hx'' hy'' _ ht).2
    rw [heq,Finset.sum_range_succ,←add_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      ((pull_contract (clockU f ρ w) hb (t n) (t n) _ _).trans hi) hq.le)
#print axioms cap_ket
#print axioms transition
#print axioms successive

end ADM.Quantum.Osgood.Quadratic
