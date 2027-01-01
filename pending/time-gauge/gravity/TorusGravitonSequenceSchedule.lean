import TorusGravitonSequenceDense

/-! # One slowly growing probe count for every fixed launch state -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}


/-- All recorded amplitudes for up to 2n probes at arbitrary times,
and the explicit two-epoch experiment with n shots at each epoch. -/
structure Covers (T : ℝ) (M : End) (V : ℝ → Motion) (x : Hilbert) (n : ℕ) (d : ℝ) : Prop where
  script : ∀ m ≤ 2*n, ∀ ts : Fin m → ℝ, (∀ i, |ts i| ≤ T) → (run M V ts).Close x d
  epochs : ∀ s t : ℝ, |s| ≤ T → |t| ≤ T → (pair M V n s t).Close x d

theorem Tracks.covers (p : Tracks T K U) (hx : ‖x‖ = 1) (n : ℕ) (hd : 0 < d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Covers T (K h) (U h) x n d := by
  let r := d/(2*n+1)
  have hr : 0 < r := by unfold r; positivity
  have hb : 2*(n:ℝ)*r ≤ d := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)]
    linarith
  filter_upwards [p.run_close hx hr,p.pair_close hx hr] with h h₁ h₂
  constructor
  · intro m hm ts ht
    have hm' : (m:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hm
    exact (h₁ _ _ ht).weaken (by positivity)
      ((mul_le_mul_of_nonneg_right hm' hr.le).trans hb)
  · intro s t hs ht
    exact (h₂ n s t hs ht).weaken (by positivity) hb

theorem Covers.transfer {V : ℝ → Motion} (p : Covers T M V y n a)
    (ha : 0 ≤ a) (hl : a + 2*‖x-y‖ ≤ d) : Covers T M V x n d where
  script m hm ts ht := ((p.script m hm ts ht).transfer ha x).weaken (by positivity) hl
  epochs s t hs ht := ((p.epochs s t hs ht).transfer ha x).weaken (by positivity) hl

structure Schedule (T : ℝ) (K : ℝ → End) (U : ℝ → ℝ → Motion) (N : ℝ → ℕ) : Prop where
  grows : Tendsto N (𝓝[>] (0:ℝ)) atTop
  uniform : ∀ x : Hilbert, ‖x‖ = 1 → ∀ d : ℝ, 0 < d →
    ∀ᶠ h in 𝓝[>] (0:ℝ), Covers T (K h) (U h) x (N h) d

/-- The order of quantifiers matters. Neither the unknown state nor the
unknown advances enter the resolution schedule. Convergence in the input
is pointwise strong, not uniform on the sphere. -/
theorem Tracks.schedule (p : Tracks T K U) : ∃ N, Schedule T K U N := by
  obtain ⟨v,hv,dense⟩ := launch_net
  let P := fun (h : ℝ) (n : ℕ) => ∀ i : Fin (n+1),
    Covers T (K h) (U h) (v i.val) n (1/((n:ℝ)+1))
  have hp (n : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), P h n :=
    eventually_all.mpr fun i => p.covers (hv i.val) n (by positivity)
  obtain ⟨N,hN,hp'⟩ := diagonal P hp
  refine ⟨N,hN,fun x hx d hd => ?_⟩
  obtain ⟨i,hi⟩ := dense x hx (d/4) (by positivity)
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hN).eventually
    (gt_mem_nhds (half_pos hd))
  filter_upwards [hp',hN.eventually (eventually_ge_atTop i),he] with h hh h₁ h₂
  have h₃ := hh (⟨i,Nat.lt_succ_of_le h₁⟩ : Fin (N h+1))
  change 1 / ((N h:ℝ)+1) < d/2 at h₂
  apply h₃.transfer (by positivity)
  change 1 / ((N h:ℝ)+1) + 2*‖x - v i‖ ≤ d
  linarith

#print axioms Tracks.covers
#print axioms Tracks.schedule

end ADM.Quantum.Osgood.Pair.Sequence
