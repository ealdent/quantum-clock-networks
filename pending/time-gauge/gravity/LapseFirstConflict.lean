import LapseFirstDistribution

/-! # The first spatial derivative is still too weak to absorb the contact -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : Array 1 E}

theorem paired_increment (s : Array 1 E) (N : ℕ) :
    paired s (N+1) = paired s N + (Band.fluxSum s N + Band.fluxSum s (N+1)) :=
  pair_succ _ _

/-- A finite initial segment of negative entries cannot cancel the growing tail. -/
theorem dominates (hr : Rises s) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*C < paired s N := by
  let B := |C|+1
  have hb : 0 ≤ B := by unfold B; positivity
  have hu : ∀ᶠ k in atTop, B ≤ Band.fluxSum s k := by
    filter_upwards [hr B] with k hk
    have h : 0 ≤ Band.harmonic k := sum_nonneg fun n _ => one_div_nonneg.mpr (Band.r_pos n).le
    exact (le_mul_of_one_le_right hb (le_add_of_nonneg_right h)).trans hk.le
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  have hs (n : ℕ) (hn : m ≤ n) :
      ((n:ℝ)-m)*B + paired s m ≤ paired s n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [paired_increment,Nat.cast_succ]
      linarith only [hm n hn,hm (n+1) (by omega),ih,hb]
  filter_upwards [eventually_ge_atTop m,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((m:ℝ)*B - paired s m))] with n hn h
  have hC : C + 1 ≤ B := add_le_add (le_abs_self C) le_rfl
  linarith only [h,hs n hn,mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

theorem not_rises (hd : OrderOne u.ψ.val D)
    (he : Edges (squared P) u (One.field d) D β) :
    ¬ Rises ((squared P).probes u) := by
  intro hr
  obtain ⟨C,_,hb⟩ := distribution_bound P hd he
  obtain ⟨n,hn⟩ := (dominates hr C).exists
  exact hn.not_ge ((le_abs_self _).trans (hb n))

theorem blank (h : One.Readout u (One.field d)) (hc : Contact u d l κ)
    (hm : Matched l m u) (hk : κ ≠ 0) (hd : OrderOne u.ψ.val D)
    (he : Edges (squared P) u (One.field d) D β) :
    Blank P d u.ψ.val := by
  have hv : Blank (squared P) d u.ψ.val := by
    by_contra hx
    exact not_rises P hd he
      (required _ h hc hm (charged _ hx hk))
  filter_upwards [hv] with z hz hx
  filter_upwards [hz hx] with y hy hw
  apply hy
  rw [squared_w,Cap.sample,map_pow]
  exact pow_ne_zero _ hw

#print axioms paired_increment
#print axioms dominates
#print axioms not_rises
#print axioms blank

end ADM.LapseShell.First
