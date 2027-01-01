import GowdyTomographyAdaptive

/-! # Simultaneous inference of launch and observation areas

The error is the maximum of the two absolute log-area errors. On sets
with compact closure, arbitrarily precise uniform inference by a fixed
finite design for each requested accuracy and confidence is possible
exactly when the closure has at most one diagonal point.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000

variable {K : Set Point} {δ ρ : ℝ} {s r : Time}

def Uniform (K : Set Point) : Prop :=
  ∀ δ ρ : ℝ, 0 < δ → 0 < ρ →
    ∃ (T : Test) (N : ℕ) (D : T.Counts N → Answer), 0 < N ∧ ∀ z ∈ K,
      (experiment (T.design N) z).real (failure (T.decode D) z δ) ≤ ρ

/-- The same settings work for every risk budget. Only the number of
copies and the rational lookup table need be chosen subsequently. -/
theorem finite_reading (hK : IsCompact K) (hk : UniqueDiagonal K) (hd : 0 < δ) :
    ∃ T : Test, ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, m ≤ N →
      ∃ D : T.Counts N → Answer, ∀ z ∈ K,
        (experiment (T.design N) z).real (failure (T.decode D) z δ) ≤ ρ := by
  obtain ⟨T,hT⟩ := finite_design hK hk (half_pos hd)
  refine ⟨T,fun ρ hr => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt ((T.settings.card:ℝ)/(4*(T.tol:ℝ)^2*ρ))
  refine ⟨m+1,Nat.succ_pos _,fun N hN => ?_⟩
  have hn : 0 < N := (Nat.succ_pos _).trans_le hN
  have hρ := T.risk_le hr hn (hm.le.trans (by exact_mod_cast Nat.le_of_succ_le hN))
  obtain ⟨D,hD⟩ := hT.table hd N
  exact ⟨D,fun _ hz => (hD.failure_bound hz hn).trans hρ⟩

theorem uniform_on (hK : IsCompact K) (hk : UniqueDiagonal K) : Uniform K := by
  intro δ ρ hd hr
  obtain ⟨T,hT⟩ := finite_reading hK hk hd
  obtain ⟨N,hN,h⟩ := hT ρ hr
  obtain ⟨D,hD⟩ := h N le_rfl
  exact ⟨T,N,D,hN,hD⟩

theorem compact_reading (hK : IsCompact K) (hk : ∀ z ∈ K, z.1 ≠ z.2) : Uniform K :=
  uniform_on hK (off_diagonal hk)

theorem Uniform.necessary (h : Uniform K) : UniqueDiagonal (closure K) := by
  intro s r hs hr
  by_contra hn
  have hne : log s ≠ log r := fun he => hn
    (Subtype.ext (by rw [← exp_log s.property,← exp_log r.property,he]))
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨T,N,D,_,hD⟩ := h (|log s-log r|/3) (1/4) (by positivity) (by norm_num)
  obtain ⟨z,hz,he⟩ := no_uniform hs hr
    (show 2*(|log s-log r|/3) < |log s-log r| by linarith)
    (show (1:ℝ)/4 < 1/2 by norm_num) (T.design N) (T.decode D)
  exact he.not_ge (hD z hz)

theorem uniform_iff (hK : IsCompact (closure K)) :
    Uniform K ↔ UniqueDiagonal (closure K) := by
  refine ⟨Uniform.necessary,fun hk δ ρ hd hr => ?_⟩
  obtain ⟨T,N,D,hN,hD⟩ := uniform_on hK hk δ ρ hd hr
  exact ⟨T,N,D,hN,fun z hz => hD z (subset_closure hz)⟩

def later (s : Time) (n : ℕ) : Time :=
  ⟨(s:ℝ)+1/((n:ℝ)+1),by
    change (0:ℝ) < (s:ℝ)+1/((n:ℝ)+1)
    exact add_pos s.property (by positivity)⟩

theorem forward (s : Time) (n : ℕ) : s < later s n :=
  show (s:ℝ) < (s:ℝ)+1/((n:ℝ)+1) from lt_add_of_pos_right _ (by positivity)

theorem short_limit (s : Time) :
    Tendsto (fun n => (s,later s n)) atTop (𝓝 (s,s)) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr ?_)
  simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (s:ℝ)

/-- A strictly forward example. Past every cutoff, one of the two
launches has too high a failure probability at a delay 1/(n+1). -/
theorem short_obstruction {ι : Type} [Fintype ι] (hd : 2*δ < |log s-log r|)
    (hρ : ρ < 1/2) (d : ι → Setting) (read : (ι → Bool) → ℝ × ℝ) (L : ℕ) :
    ∃ n ≥ L,
      ρ < (experiment d (s,later s n)).real (failure read (s,later s n) δ) ∨
      ρ < (experiment d (r,later r n)).real (failure read (r,later r n) δ) := by
  let B : Set Point := {z | ∃ n ≥ L, z = (s,later s n) ∨ z = (r,later r n)}
  have hs : (s,s) ∈ closure B := mem_closure_of_tendsto (short_limit s)
    ((eventually_ge_atTop L).mono (fun n hn => ⟨n,hn,Or.inl rfl⟩))
  have hr : (r,r) ∈ closure B := mem_closure_of_tendsto (short_limit r)
    ((eventually_ge_atTop L).mono (fun n hn => ⟨n,hn,Or.inr rfl⟩))
  obtain ⟨z,⟨n,hn,h⟩,he⟩ := no_uniform hs hr hd hρ d read
  refine ⟨n,hn,?_⟩
  rcases h with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he

#print axioms finite_reading
#print axioms compact_reading
#print axioms Uniform.necessary
#print axioms uniform_iff
#print axioms forward
#print axioms short_limit
#print axioms short_obstruction
end ADM.Gowdy.Endpoints.Tomography
