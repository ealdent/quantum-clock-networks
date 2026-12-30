import EinsteinLoopScale

/-! # Both terminal phase terms have the critical lattice scaling -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {f : ℝ → ℂ}

def phaseAt (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (g : Triad) := cost s t c f g n

/-- A global bound with soft legs and a matching lower bound on the TT cone. -/
structure Critical (F : Triad → ℝ) : Prop where
  lower : ∃ A R : ℝ, 0 < A ∧
    (∀ g, R ≤ (frequencies g).sum → 0 ≤ F g) ∧
    ∀ g, R ≤ (frequencies g).sum →
      (1/200:ℝ) * (frequencies g).sum^2 ≤ |V g| → A / (frequencies g).sum^6 ≤ F g
  upper : ∃ C : ℝ, 0 < C ∧ ∀ g,
    |F g| * (frequencies g).sum^2 * (frequencies g).prod ≤ C * e₁ (frequencies g)

theorem critical_of_scale {F : Triad → ℝ} {A B R : ℝ} (hc : c ≠ 0)
    (ha : 0 < A) (hb : 0 < B)
    (hl : ∀ g, R ≤ (frequencies g).sum → density c g * A ≤ F g * (frequencies g).sum^7)
    (hu : ∀ g, |F g| * (frequencies g).sum^6 ≤ density c g * (B * e₁ (frequencies g))) :
    Critical F := by
  have hH := Complex.ofReal_ne_zero.mp (rate_ne hc)
  constructor
  · refine ⟨hubble c^6/10000*A,R,by positivity,fun g hg => ?_,fun g hg hV => ?_⟩
    · exact nonneg_of_mul_nonneg_left
        ((mul_nonneg (density_nonneg _ _) ha.le).trans (hl g hg))
        (pow_pos (frequencies g).positive _)
    · have hs := (frequencies g).positive
      apply (div_le_iff₀ (pow_pos hs _)).mpr
      apply (mul_le_mul_iff_left₀ hs).mp
      rw [mul_right_comm,mul_assoc (F g),← pow_succ]
      exact (mul_le_mul_of_nonneg_right (cone_density c g hV) ha.le).trans (hl g hg)
  · obtain ⟨D,hD,hv⟩ := V_bound
    refine ⟨4*hubble c^6*D^2*B,by positivity,fun g => ?_⟩
    let T := frequencies g
    have hs := T.positive
    have hp := prod_pos T
    have hE := e₁_pos T
    have hx := hu g
    rw [density_eq,div_mul_eq_mul_div] at hx
    apply (mul_le_mul_iff_left₀ (pow_pos hs 4)).mp
    calc
      _ = |F g| * T.sum^6 * T.prod := by change |F g| * T.sum^2 * T.prod * T.sum^4 = _; ring
      _ ≤ 4 * hubble c^6 * |V g|^2 * (B * e₁ T) := (le_div_iff₀ hp).mp hx
      _ ≤ 4 * hubble c^6 * (D * T.sum^2)^2 * (B * e₁ T) := by
        gcongr
        exact hv g
      _ = 4*hubble c^6*D^2*B * e₁ T * T.sum^4 := by ring

theorem critical_six (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) :
    Critical (phaseAt s t c f 6) := by
  obtain ⟨A,hA,ha'⟩ := mass_jet_lower h hc ha 3
  obtain ⟨B,hB,hb'⟩ := mass_jet_upper h hc 3
  have hh (g : Triad) : phaseAt s t c f 6 g * (frequencies g).sum^7 =
      density c g * mass s t c (jet c (slow c f g) 3) := cost_even h hc g 3
  refine critical_of_scale (R := 0) hc hA hB (fun g _ => ?_) (fun g => ?_)
  · rw [hh]
    exact mul_le_mul_of_nonneg_left (ha' g) (density_nonneg _ _)
  · have hs := (frequencies g).positive
    have hd := density_nonneg c g
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [mul_assoc,← pow_succ,← abs_of_pos (pow_pos hs 7),← abs_mul,hh,
      abs_mul,abs_of_nonneg hd,mul_assoc (density c g),mul_assoc B]
    exact mul_le_mul_of_nonneg_left ((hb' g).trans (le_mul_of_one_le_right hB.le
      (e₁_lower _))) hd

theorem critical_five (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Critical (phaseAt s t c f 5) := by
  obtain ⟨A,B,R,hA,hB,hU,hL⟩ := fifth_scale h hr hc ha
  refine critical_of_scale (R:=R) hc hA hB (fun g hg => ?_) (fun g => ?_)
  · unfold phaseAt
    rw [show (7:ℕ)=6+1 from rfl,pow_succ,← mul_assoc,cost_five,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (density_nonneg _ _)
    exact (le_mul_of_one_le_right hA.le (e₁_lower _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hL g hg) (frequencies g).positive.le)
  · unfold phaseAt
    rw [← abs_of_pos (pow_pos (frequencies g).positive 6),← abs_mul,cost_five,abs_mul,
      abs_of_nonneg (density_nonneg c g)]
    exact mul_le_mul_of_nonneg_left (hU g) (density_nonneg _ _)

theorem orient_V (e : Catalog) (g : Triad) : V (Burst.orient e g).val = V g := by
  rw [Burst.orient]
  split
  · rfl
  · simp only [V,Burst.swap,EinsteinVertex.vertex]
    ring

theorem Critical.escape {F : Triad → ℝ} (h : Critical F) (e : Catalog) :
    Tendsto (fun K => ∑ g ∈ cutoff e K, F g.val) atTop atTop := by
  obtain ⟨A,R,hA,hn,hb⟩ := h.lower
  have h' : ¬ Summable (fun g : Ordered e => F g.val) := by
    apply Shell.weight_test e _ (R:=R) hA
    intro g _ _ _ hV hg
    have he := hb (Burst.orient e g).val (by rwa [Shell.orient_sum])
      (by rwa [Shell.orient_sum,orient_V])
    rwa [Shell.orient_sum] at he
  have ht : ∀ᶠ g : Ordered e in cofinite, 0 ≤ F g.val :=
    ((cofinite_sum e).eventually (eventually_ge_atTop R)).mono fun g hg => hn _ hg
  exact (divergent_sums ht h').comp (cutoff_tendsto e)

#print axioms critical_six
#print axioms critical_five
#print axioms Critical.escape
end ADM.Quantum.HJ.TensorCubic.Loop
