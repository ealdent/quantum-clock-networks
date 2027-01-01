import LapseMatchNextRise

/-! # On one fixed state the signed flux exceeds every harmonic-square bound -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Quantum MeasureTheory Finset
open Phase (Patch)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


open Band
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : Array 1 E}

omit [InnerProductSpace ℂ E] in
theorem small_tail {A : ℝ} (hm : ∀ N, ∑ n ∈ range N, M s n ≤ A)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, ∑ n ∈ range N \ range K, M s n ≤ δ := by
  let f N := ∑ n ∈ range N, M s n
  have ha : BddAbove (Set.range f) := ⟨A,by rintro _ ⟨n,rfl⟩; exact hm n⟩
  obtain ⟨_,⟨K,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) hd)
  refine ⟨K,fun N hn => ?_⟩
  have he : (∑ n ∈ range N \ range K, M s n) + f K = f N := sum_sdiff (range_mono hn)
  linarith only [he,hk,le_csSup ha (Set.mem_range_self N)]

theorem tail_contact (T : Finset ℕ) :
    (∑ n ∈ T, Band.signal s n / r n)^2 ≤
      (2 * ∑ n ∈ T, Band.cost s n) * (∑ n ∈ T, M s n) := by
  have hn (n : ℕ) : 0 ≤ Band.signal s n / r n :=
    div_nonneg (signal_nonneg s n) (r_pos n).le
  have hc (n : ℕ) : 0 ≤ 2 * Band.cost s n := mul_nonneg (by norm_num) (cost_nonneg s n)
  have hm (n : ℕ) : 0 ≤ M s n := power_nonneg _
  have h := sum_mul_sq_le_sq_mul_sq T (fun n => Real.sqrt (2 * Band.cost s n))
    (fun n => Real.sqrt (M s n))
  simp only [Real.sq_sqrt (hc _),Real.sq_sqrt (hm _),← Finset.mul_sum] at h
  exact le_trans (pow_le_pow_left₀ (sum_nonneg fun n _ => hn n)
    (sum_le_sum fun n _ => measure_one s n) 2) h

theorem tail_energy {b δ : ℝ} (hs : ∀ n, Band.signal s n = b)
    {K N : ℕ} (hn : K ≤ N) (hm : ∑ n ∈ range N \ range K, M s n ≤ δ) :
    3 * (b * (harmonic N - harmonic K))^2 ≤ total s N * δ := by
  let T := range N \ range K
  have hn' : 0 ≤ ∑ n ∈ T, M s n := sum_nonneg fun n _ => power_nonneg _
  have hc : 6 * ∑ n ∈ T, Band.cost s n ≤ total s N :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun n _ _ => cost_nonneg s n)) (by norm_num : (0:ℝ) ≤ 6)).trans (global_bound s N)
  have he : ∑ n ∈ T, Band.signal s n / r n = b * (harmonic N - harmonic K) := by
    simp only [hs,harmonic,← sum_sdiff (range_mono hn : range K ⊆ range N) (f:=fun n => 1/r n),
      add_sub_cancel_right,mul_sum,← mul_div_assoc,mul_one,T]
  rw [← he]
  refine le_trans ?_ (mul_le_mul hc hm hn' (total_nonneg _ _))
  linarith only [tail_contact (s:=s) T]

def Superquadratic (s : Array 1 E) :=
  ∀ C : ℝ, ∀ᶠ N in atTop, C * (1+harmonic N)^2 < fluxSum s N

/-- The initial segment and its cost can be held fixed while the
remaining state mass is made arbitrarily small. -/
theorem exceeds {A b D : ℝ} (hb : 0 < b) (hd : 0 ≤ D)
    (hs : ∀ n, Band.signal s n = b) (hm : ∀ N, ∑ n ∈ range N, M s n ≤ A)
    (ht : ∀ N, total s N ≤ D + 8 * fluxSum s N) : Superquadratic s := by
  intro C
  let L := D + 8*|C| + 1
  let δ := b^2 / (2*L)
  have hl : 0 < L := by unfold L; positivity
  have hd' : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := small_tail hm hd'
  filter_upwards [eventually_ge_atTop K,harmonic_diverges.eventually (eventually_ge_atTop 0),
    harmonic_diverges.eventually (eventually_ge_atTop (2*harmonic K+1))] with N hn h0 hg
  by_contra! he
  let x := 1 + harmonic N
  have hx : 1 ≤ x := by unfold x; linarith only [h0]
  have hy : total s N ≤ L*x^2 := by
    unfold L x
    linarith only [ht N,he,le_mul_of_one_le_right hd (one_le_pow₀ hx (n:=2)),
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg x),sq_nonneg x]
  have hz : (b * x / 2)^2 ≤ (b * (harmonic N - harmonic K))^2 :=
    pow_le_pow_left₀ (by have := zero_lt_one.trans_le hx; positivity)
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by unfold x; linarith) hb.le) _
  have hi : L*x^2*δ = b^2*x^2/2 := by unfold δ; field_simp
  have hp : 0 < b^2 * x^2 := by have := zero_lt_one.trans_le hx; positivity
  linarith only [hz,hi,hp,tail_energy hs hn (hK N hn),mul_le_mul_of_nonneg_right hy hd'.le]

def LowerSquare (s : Array 1 E) :=
  ∃ C : ℝ, ∀ᶠ N in atTop, -(C * (1 + harmonic N)^2) ≤ fluxSum s N

theorem from_square {J : Cut E} (hr : Superquadratic (view J.keep s))
    (hl : LowerSquare (view J.drop s)) : Superquadratic s := by
  obtain ⟨A,hA⟩ := hl
  intro C
  filter_upwards [hr (C+A),hA] with N hp hq
  rw [← split_flux J s N]
  linarith only [hp,hq]

theorem Superquadratic.rises (hr : Superquadratic s) : Rises s := by
  intro C
  filter_upwards [hr |C|,harmonic_diverges.eventually (eventually_ge_atTop 0)] with N hp hq
  refine lt_of_le_of_lt ?_ hp
  have hx : 1 ≤ 1 + harmonic N := le_add_of_nonneg_right hq
  exact mul_le_mul (le_abs_self C) (by nlinarith only [hx]) (by positivity) (abs_nonneg _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

variable (P : Patch l m) {J : Cut (Torus.State μ F)}

theorem retained_square (h : One.Readout u A) (hc : Contact u d l κ)
    (ha : Separates J u l m) (hv : 0 < strength P d u.ψ.val κ) :
    Superquadratic (view J.keep (P.probes u)) := by
  refine exceeds hv (fixed_nn P u) ?_ (A:=mark P u) ?_ (retained_total P h ha)
  · exact fun n => (same_signal J P u ha.tests n).trans (Dual.signal P h hc n)
  · exact fun N => (sum_le_sum fun _ _ => keep_power J _).trans (marks P h N)

theorem square_rise (h : One.Readout u A) (hc : Contact u d l κ)
    (ha : Separates J u l m) (hb : LowerSquare (view J.drop (P.probes u)))
    (hv : 0 < strength P d u.ψ.val κ) : Rises (P.probes u) :=
  (from_square (retained_square P h hc ha hv) hb).rises

#print axioms small_tail
#print axioms tail_contact
#print axioms tail_energy
#print axioms exceeds
#print axioms from_square
#print axioms Superquadratic.rises
#print axioms retained_square
#print axioms square_rise

end ADM.LapseShell.Dual.Split
