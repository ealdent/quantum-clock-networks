import TorusGravitonCentralRead
import TorusGravitonEscapeWeak

/-! # Simultaneous extraction of disjoint occupation shells

This step uses actual escape of both branches from every fixed
particle-number bound. Weak overlap alone would not suffice.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open Escape (project bounded)
open scoped Classical
variable {x y : ℝ → Hilbert}

/-- The probability of any fixed bound on total occupation tends to zero. -/
def Escapes (x : ℝ → Hilbert) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ‖project (bounded n) (x h)‖ < ε

theorem state_escapes {s c a t : ℝ} {u : TorusAtlas.Atlas s c}
    (w : TorusAtlas.Clip.Window u a) (ρ : TorusQuantum.Width)
    {β : ScaleTT.Frame} (hm : Matched s β) (ht : t ≠ 0) (ha : |t| ≤ a) :
    Escapes (fun h => state β ρ w h t) := by
  intro n ε he
  filter_upwards [Escape.finite_particles w ρ hm n (abs_pos.mpr ht) he] with h hh
  simpa only [one_smul] using hh t le_rfl ha 1 norm_one

def shell (n m : ℕ) : Set AllOcc := bounded m \ bounded n

private theorem short_mono {n m : ℕ} (h : n ≤ m) (x : Hilbert) :
    ‖x-project (bounded m) x‖ ≤ ‖x-project (bounded n) x‖ := by
  have hm : bounded n ⊆ bounded m := fun _ e => le_trans e h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Escape.project_distance,Escape.project_distance]
  exact sub_le_sub_left
    (pow_le_pow_left₀ (norm_nonneg _) (Escape.project_mono hm x) 2) _

private theorem shell_error {n m : ℕ} (h : n ≤ m) (x : Hilbert) :
    ‖x-project (shell n m) x‖ ≤ ‖x-project (bounded m) x‖ + ‖project (bounded n) x‖ := by
  have hm : bounded n ⊆ bounded m := fun _ e => le_trans e h
  have eq : project (shell n m) x = project (bounded m) x - project (bounded n) x := by
    refine Subtype.ext (lp.ext (funext fun μ => ?_))
    change (project (shell n m) x).val μ =
      (project (bounded m) x).val μ - (project (bounded n) x).val μ
    by_cases hn : μ ∈ bounded n
    · simp [Escape.project_apply,shell,hn,hm hn]
    simp [Escape.project_apply,shell,hn]
  rw [eq,sub_sub_eq_add_sub,add_sub_right_comm]
  exact norm_add_le _ _

private abbrev Cut := Set.Ioi (0:ℝ) × ℕ

private theorem next_cut (hx : Escapes x) (hy : Escapes y) (n : ℕ) (b : Cut) :
    ∃ d : Cut, d.1.val < b.1.val ∧ d.1.val < 1/((n:ℝ)+1) ∧ b.2 ≤ d.2 ∧
      ‖x d.1.val-project (shell b.2 d.2) (x d.1.val)‖ < 1/((n:ℝ)+1) ∧
      ‖y d.1.val-project (shell b.2 d.2) (y d.1.val)‖ < 1/((n:ℝ)+1) := by
  let ε : ℝ := 1/((n:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < b.1.val ∧ t < ε ∧
      ‖project (bounded b.2) (x t)‖ < ε/2 ∧ ‖project (bounded b.2) (y t)‖ < ε/2 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show 0 < b.1.val from b.1.property)),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds he),
      hx b.2 _ (half_pos he),hy b.2 _ (half_pos he)] with t ht h₁ h₂ hu hv
    exact ⟨ht,h₁,h₂,hu,hv⟩
  obtain ⟨t,ht,hb,ht',hu,hv⟩ := h.exists
  obtain ⟨p,hp⟩ := Escape.short (x t) (half_pos he)
  obtain ⟨q,hq⟩ := Escape.short (y t) (half_pos he)
  let m := max b.2 (max p q)
  have hm : b.2 ≤ m := le_max_left _ _
  refine ⟨(⟨t,ht⟩,m),hb,ht',hm,?_,?_⟩
  · exact (shell_error hm (x t)).trans_lt ((add_lt_add ((short_mono (show p ≤ m by unfold m; omega) _).trans_lt hp) hu).trans_eq (add_halves ε))
  · exact (shell_error hm (y t)).trans_lt ((add_lt_add ((short_mono (show q ≤ m by unfold m; omega) _).trans_lt hq) hv).trans_eq (add_halves ε))

/-- Select a common sequence for the two branches. Neither branch is
assumed to have finite expected particle number. -/
theorem extract (hx : Escapes x) (hy : Escapes y) :
    ∃ (h : ℕ → ℝ) (S : ℕ → Set AllOcc),
      StrictAnti h ∧ Tendsto h atTop (𝓝[>] 0) ∧
      (∀ n m, n ≠ m → Disjoint (S n) (S m)) ∧
      Tendsto (fun n => ‖x (h n)-project (S n) (x (h n))‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖y (h n)-project (S n) (y (h n))‖) atTop (𝓝 0) := by
  choose step hs using next_cut hx hy
  let c : ℕ → Cut := Nat.rec (motive:=fun _ => Cut) (⟨1,show (0:ℝ) < 1 from zero_lt_one⟩,0) step
  let h (n : ℕ) := (c (n+1)).1.val
  let S (n : ℕ) := shell (c n).2 (c (n+1)).2
  have hm : Monotone (fun n => (c n).2) := monotone_nat_of_le_succ fun n =>
    (hs n (c n)).2.2.1
  have hd (n m : ℕ) (hlt : n < m) : Disjoint (S n) (S m) := by
    exact Set.disjoint_left.mpr fun _ hn hm' => hm'.2 (le_trans hn.1 (hm hlt))
  refine ⟨h,S,strictAnti_nat_of_succ_lt fun n => (hs (n+1) (c (n+1))).1,?_,?_,?_,?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (c (n+1)).1.property⟩
    exact squeeze_zero (fun n => (show 0 < h n from (c (n+1)).1.property).le)
      (fun n => (hs n (c n)).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n m hne
    exact (lt_or_gt_of_ne hne).elim (hd n m) (fun hl => (hd m n hl).symm)
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hs n (c n)).2.2.2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hs n (c n)).2.2.2.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms state_escapes
#print axioms extract

end ADM.Quantum.Osgood.Pair.Central
