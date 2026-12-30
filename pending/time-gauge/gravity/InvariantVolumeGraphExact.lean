import InvariantVolumeGraph
import InvariantVolumeGraphLocal
import HJJetPolynomial

/-! # Sampling forces compact volume support

The only sampling hypothesis is membership in L² for every polynomial
wave. It implies uniform spatial bounds for each fixed derivative order
and almost-sure upper and lower volume bounds. The graph result therefore
needs no independent volume or tail assumption.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem common_bounds {ι : Type*} [Countable ι] (a : ι → L) :
    ∃ c : ι → ℝ, ∀ᵐ w ∂μ, ∀ i x, |eval x (region.read (s.q w) (a i))| ≤ c i := by
  choose c hc using fun i => s.local_bound (a i)
  exact ⟨c,ae_all_iff.mpr hc⟩

private def derivativeLabel (a : L) : List I → L
  | [] => a
  | i :: is => region.space.d i (derivativeLabel a is)

private theorem derivativeLabel_read (z : Q) (a : L) (is : List I) :
    region.read z (derivativeLabel a is) = Contact.partials is (region.read z a) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [derivativeLabel,Region.read_space,ih]
    rfl

theorem all_partials (a : L) :
    ∃ c : List I → ℝ, ∀ᵐ w ∂μ, ∀ is x,
      |eval x (Contact.partials is (region.read (s.q w) a))| ≤ c is := by
  simpa only [derivativeLabel_read] using s.common_bounds (derivativeLabel a)

theorem value_bound (a : L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂μ, |region.calculus.value (s.q w) a| ≤ c := by
  obtain ⟨B,hB⟩ := s.local_bound a
  let c := |B|+1
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [hB] with w hw
  let f := region.read (s.q w) a
  have h (x : Point) : |eval x f| < c := (hw x).trans_lt
    ((le_abs_self _).trans_lt (lt_add_one _))
  have l := avg_pos (c • (1:R) + f) (fun x => by
    rw [map_add,map_smul,map_one,smul_eq_mul,mul_one]
    linarith only [(abs_lt.mp (h x)).1])
  have u := avg_pos (c • (1:R) - f) (fun x => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add,map_smul,avg_one,smul_eq_mul,mul_one] at l
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one] at u
  change |avg f| ≤ c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem wave_bound (p : Wave) : ∃ c : ℝ, ∀ᵐ w ∂μ, ‖p.val (s.q w)‖ ≤ c := by
  refine induct_wave (fun p => ∃ c : ℝ, ∀ᵐ w ∂μ, ‖p.val (s.q w)‖ ≤ c) ?_ ?_ ?_ ?_ p
  · exact ⟨1,Eventually.of_forall fun w => by rw [seed_apply,norm_one]⟩
  · rintro p q ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨b+c,?_⟩
    filter_upwards [hb,hc] with w hp hq
    rw [Submodule.coe_add,Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  · rintro z p ⟨c,hc⟩
    refine ⟨‖z‖*c,?_⟩
    filter_upwards [hc] with w hp
    rw [Submodule.coe_smul,Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · rintro a p ⟨b,hb⟩
    obtain ⟨c,hc,he⟩ := s.value_bound a
    refine ⟨c*b,?_⟩
    filter_upwards [hb,he] with w hp h
    rw [mult_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h hp (norm_nonneg _) hc.le

theorem density_bounds :
    ∃ b c : ℝ, 0 < b ∧ ∀ᵐ w ∂μ, ∀ x : Point,
      b ≤ eval x (g (s.q w)).v ∧ eval x (g (s.q w)).v ≤ c := by
  obtain ⟨c,hc⟩ := s.local_bound metric.v
  obtain ⟨d,hd⟩ := s.local_bound metric.w
  have hd' : 0 < |d|+1 := by positivity
  refine ⟨(|d|+1)⁻¹,c,inv_pos.mpr hd',?_⟩
  filter_upwards [hc,hd] with w h k
  intro x
  simp only [read_v] at h
  simp only [read_w] at k
  refine ⟨(inv_le_iff_one_le_mul₀ hd').mpr ?_,(le_abs_self _).trans (h x)⟩
  have e := congrArg (eval x) (g (s.q w)).volume
  rw [map_mul,map_one] at e
  exact e.ge.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((k x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
      (g_positive _ _).le)

theorem volumeBound : s.VolumeBound := by
  obtain ⟨c,hc,he⟩ := s.value_bound metric.v
  exact ⟨c,hc,he.mono fun _ h => (le_abs_self _).trans h⟩

theorem volumeDense : s.VolumeDense := s.bounded_volume_dense s.volumeBound

theorem closure_spatialGraph_exact (u : Interaction) (Λ : ℝ)
    (hv : ∀ p ∈ spatialKernel,
      (0,s.embed (mult metric.v p)) ∈ closure (s.spatialGraph u Λ)) :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange :=
  s.closure_spatialGraph u Λ s.volumeBound hv

#print axioms common_bounds
#print axioms all_partials
#print axioms value_bound
#print axioms wave_bound
#print axioms density_bounds
#print axioms volumeBound
#print axioms volumeDense
#print axioms closure_spatialGraph_exact
end ADM.Quantum.HJ.Oscillation.Sampling
