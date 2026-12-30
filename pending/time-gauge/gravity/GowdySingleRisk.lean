import GowdySinglePOVM

/-! # Error bounds for one readout of one propagated physical preparation -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

open Set Physical
open Endpoints.Tomography (logs logs_continuous)
open scoped Classical

def missed (table : A → Pair) (z : Point) (δ : ℝ) :=
  Finset.univ.filter (fun a => δ ≤ dist (logs z) (table a))

/-- Failure probability for a single physical vector and a single instrument.
No input to the estimator depends on either unknown endpoint. -/
def risk (x : fixed) (B : Instrument A fixed) (table : A → Pair) (z : Point) (δ : ℝ) :=
  B.mass (Physical.evolve z.1 z.2 x) (missed table z δ)

theorem Forbidden.log_errors {K : Set Point} (hu : Endpoints.Tomography.UniqueDiagonal K)
    {δ : ℝ} (hd : 0 < δ) :
    Forbidden K {p : Point × Point | δ ≤ dist (logs p.1) (logs p.2)} := by
  refine ⟨isClosed_le continuous_const
    ((logs_continuous.comp continuous_fst).dist (logs_continuous.comp continuous_snd)),?_⟩
  intro z hz w hw he hh
  have hi := diagonal_merge hu hz hw he
  change δ ≤ dist (logs z) (logs w) at hh
  rw [hi,dist_self] at hh
  exact hd.not_ge hh

namespace Design
variable {K : Set Point} (d : Design K)

def table (hK : IsCompact K) (n : ℕ) (t : Tape d.Letter n) :=
  logs (d.code.decode hK n t)

def error (hK : IsCompact K) (z : Point) (W : Set (Point × Point)) (n : ℕ) (r : ℝ) :=
  (d.measure r n).mass (output d.sites r z) (d.code.bad hK z W n)

theorem risk_estimate (hK : IsCompact K) {W : Set (Point × Point)} (hd : Forbidden K W) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z ∈ K, ∀ n : ℕ, 0 < n → ∀ r : ℝ, 1 ≤ r →
      d.error hK z W n r ≤ C/n + D*n/r := by
  obtain ⟨U,hU,hu⟩ := d.code.ideal_bound hK hd
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn d.disturbance_cont.continuousOn
  refine ⟨2*U,2*(1+|V|),by positivity,by positivity,?_⟩
  intro z hz n hn r hr
  have hu' := hu z hz n hn
  have hv : d.disturbance z ≤ 1+|V| := by
    have ha := hV z hz
    rw [Real.norm_eq_abs] at ha
    linarith only [ha,le_abs_self V,le_abs_self (d.disturbance z)]
  have he := (d.device_error z hr).trans
    (div_le_div_of_nonneg_right hv (zero_le_one.trans hr))
  change (shots (d.device r) n).mass (output d.sites r z) (d.code.bad hK z W n) ≤ _
  refine (shots_bound (B:=d.device r) (trial_symm (d.tests r)) (d.code.pred z)
    (output_unit d.sites hr z) n (d.code.bad hK z W n)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*n))).trans ?_
  exact le_of_eq (by ring)

/-- Choose the string length using the known launch amplitude alone. -/
def lengthFor (r : ℝ) : ℕ := ⌊Real.sqrt r⌋₊

theorem length_bounds {r : ℝ} (hr : 1 ≤ r) :
    0 < lengthFor r ∧ (lengthFor r:ℝ)^2 ≤ r ∧ Real.sqrt r ≤ 2 * lengthFor r := by
  have h : 1 ≤ lengthFor r := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_sqrt.mpr hr)
  have he : (1:ℝ) ≤ lengthFor r := by exact_mod_cast h
  have ht : (lengthFor r : ℝ) ≤ Real.sqrt r := Nat.floor_le (Real.sqrt_nonneg _)
  have hu := Nat.lt_floor_add_one (Real.sqrt r)
  change Real.sqrt r < (lengthFor r:ℝ) + 1 at hu
  exact ⟨h,(Real.le_sqrt (by positivity) (zero_le_one.trans hr)).mp ht,
    by linarith only [he,hu]⟩

theorem event_rate (hK : IsCompact K) {W : Set (Point × Point)} (hd : Forbidden K W) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z ∈ K,
      d.error hK z W (lengthFor r) r ≤
        C / Real.sqrt r := by
  obtain ⟨U,V,hU,hV,h⟩ := d.risk_estimate hK hd
  refine ⟨2*(U+V),by positivity,?_⟩
  intro r hr z hz
  obtain ⟨hn,hs,ht⟩ := length_bounds hr
  have hp := zero_lt_one.trans_le hr
  have hn' : 0 < (lengthFor r : ℝ) := by exact_mod_cast hn
  refine (h z hz _ hn r hr).trans ?_
  have he : V*(lengthFor r:ℝ)/r ≤ V/lengthFor r := by
    rw [div_le_div_iff₀ hp hn',mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left hs hV.le
  refine (add_le_add le_rfl he).trans ?_
  rw [←add_div,div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hp),mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left ht (add_pos hU hV).le]

theorem uniform_rate (hK : IsCompact K) (hu : Endpoints.Tomography.UniqueDiagonal K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z ∈ K,
      risk (d.launch r) (d.measure r (lengthFor r)) (d.table hK (lengthFor r)) z δ ≤
        C / Real.sqrt r := by
  simpa only [error,Code.bad,Set.mem_setOf_eq,risk,missed,table,output,launch]
    using d.event_rate hK (Forbidden.log_errors hu hd)

theorem consistent (hK : IsCompact K) (hu : Endpoints.Tomography.UniqueDiagonal K)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ ∀ z ∈ K,
      risk (d.launch r) (d.measure r (lengthFor r)) (d.table hK (lengthFor r)) z δ < ε := by
  obtain ⟨C,hC,h⟩ := d.uniform_rate hK hu hd
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop ((C/ε)^2)] with r hr hr'
  refine ⟨hr,fun z hz => (h r hr z hz).trans_lt ?_⟩
  have hp := zero_lt_one.trans_le hr
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hp),mul_comm,←div_lt_iff₀ he]
  exact (Real.lt_sqrt (by positivity)).mpr hr'

end Design

#print axioms Design.risk_estimate
#print axioms Design.event_rate
#print axioms Design.uniform_rate
#print axioms Design.consistent

end ADM.Gowdy.Single
