import GowdySpectrumSquare

/-!
# The lower bound on arbitrary coherent superpositions

The Gram identity is sesquilinear, so all interference terms are
included. No nonzero off-diagonal matrix element is discarded.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

abbrev Coeff := Modes →₀ ℂ
abbrev combine (f : Modes → Sector) := Finsupp.linearCombination ℂ f

def site (A : Prescription) (i : ℕ) (w : Modes) := A.term w i

variable {A : Prescription}

theorem sum_square (h : Forward A) (i : ℕ) (x y : Coeff) :
    2 * (strength (A.F i):ℂ) *
      (⟪combine gen x,combine (site A i) y⟫_ℂ -
        (offset A i:ℂ) * ⟪combine gen x,combine gen y⟫_ℂ) =
      ⟪combine (leftAt (A.F i) i) x,combine (leftAt (A.F i) i) y⟫_ℂ +
      ⟪combine (rightAt (A.F i) i) x,combine (rightAt (A.F i) i) y⟫_ℂ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz =>
    simp only [map_add,inner_add_left]
    linear_combination hx + hz
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add,inner_add_right]
      linear_combination hy + hz
    | single z d =>
      simp only [combine,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,
        offset,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,site,Prescription.term]
      linear_combination (conj c * d) * local_square (h.pos i) (A.c i) i w z

theorem site_lower (h : Forward A) (i : ℕ) (x : Coeff) :
    offset A i * ‖combine gen x‖^2 ≤
      (⟪combine gen x,combine (site A i) x⟫_ℂ).re := by
  have e := congrArg Complex.re (sum_square h i x x)
  have nr (v : Sector) : ⟪v,v⟫_ℂ = (↑(‖v‖^2):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  simp only [nr,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.add_re,
    show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,
    mul_zero,zero_mul,add_zero,sub_zero] at e
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) (h.pos i).strength_pos)
  rw [e]
  positivity

theorem combined_sum (A : Prescription) (x : Coeff) :
    HasSum (fun i => combine (site A i) x) (combine A.act x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact hasSum_zero
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | single w c =>
    simp only [combine,Finsupp.linearCombination_single]
    exact (A.term_sum w).hasSum.const_smul c

theorem combined_lower (h : Forward A) (x : Coeff) :
    bottom A * ‖combine gen x‖^2 ≤ (⟪combine gen x,combine A.act x⟫_ℂ).re := by
  have hl := h.offset_summable.hasSum.tendsto_sum_nat.mul_const (‖combine gen x‖^2)
  have hr := (tendsto_const_nhds (x := combine gen x)).inner (𝕜 := ℂ)
    (combined_sum A x).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hl (Complex.continuous_re.continuousAt.tendsto.comp hr) ?_
  filter_upwards with n
  simp only [Function.comp_def,Finset.sum_mul,inner_sum,Complex.re_sum]
  exact Finset.sum_le_sum (fun i _ => site_lower h i x)

theorem core_repr (A : Prescription) {p : Sector × Sector} (hp : p ∈ A.core) :
    ∃ x : Coeff, combine gen x = p.1 ∧ combine A.act x = p.2 := by
  induction hp using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    exact ⟨Finsupp.single w 1,by simp [combine]⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,ex⟩ := hx
    obtain ⟨y,hy,ey⟩ := hy
    exact ⟨x+y,by simp only [map_add,hx,hy,ex,ey,Prod.fst_add,Prod.snd_add,and_self]⟩
  | smul c _ _ hx =>
    obtain ⟨x,hx,ex⟩ := hx
    exact ⟨c • x,by rw [map_smul,hx]; rfl,by rw [map_smul,ex]; rfl⟩

theorem graph_lower (h : Forward A) {p : Sector × Sector} (hp : p ∈ A.graph) :
    bottom A * ‖p.1‖^2 ≤ (⟪p.1,p.2⟫_ℂ).re := by
  have hc : IsClosed {x : Sector × Sector | bottom A * ‖x.1‖^2 ≤ (⟪x.1,x.2⟫_ℂ).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (A.core : Set (Sector × Sector))) ?_ hc hp
  intro p h0
  obtain ⟨x,hx,ex⟩ := core_repr A h0
  change bottom A * ‖p.1‖^2 ≤ (⟪p.1,p.2⟫_ℂ).re
  rw [← hx,← ex]
  exact combined_lower h x

/-- The lower bound for the actual mean on the fixed sector. -/
def edge (A : Prescription) : ℝ := bottom A / Back.period

theorem metric_lower (h : Forward A) (v : A.metricMean.domain) :
    edge A * ‖v.val‖^2 ≤ (⟪v.val,A.metricMean v⟫_ℂ).re := by
  have e := A.metricMean.mem_graph v
  rw [A.metric_graph,A.physical_graph,A.mem_physicalGraph] at e
  have b := graph_lower h e
  change bottom A * ‖v.val‖^2 ≤ (⟪v.val,period • A.metricMean v⟫_ℂ).re at b
  rw [inner_smul_right,period_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at b
  rw [edge,div_mul_eq_mul_div,div_le_iff₀ (by unfold Back.period; positivity),mul_comm _ Back.period]
  exact b

#print axioms metric_lower
#print axioms site_lower
#print axioms combined_lower
#print axioms graph_lower
end ADM.Gowdy.Operator.Spectrum
