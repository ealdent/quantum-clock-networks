import TorusResponseEvolution

/-! # Small pure-momentum waves immediately drive a homogeneous shear -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}

def start (r : ℝ) (i : ↥S) (b : Fin 2) (a : ℝ) : Input S :=
  (r,0,(0,a • unitCoord i b))

theorem start_tendsto (r : ℝ) (i : ↥S) (b : Fin 2) :
    Tendsto (start r i b) (𝓝 0) (𝓝 (r,0,0)) := by
  have e : Continuous (start r i b) := by unfold start; fun_prop
  simpa [start] using e.tendsto 0

theorem start_neutral (r : ℝ) (i : ↥S) (b : Fin 2) (a : ℝ) :
    moment (start r i b a) = 0 := by
  funext j
  rw [moment,LatticeChart.moment_coord_sum]
  simp [start,waves_apply]

theorem start_zero (u : Chart S s c) (r : ℝ) (i : ↥S) (b : Fin 2) (a : ℝ)
    {θ : Tensor R} (hθ : Probe θ) : shearReading u θ (start r i b a) = 0 := by
  simp [reading_eq u hθ,start,shearCoord_apply]

/-- Any actual family of local solutions has the computed initial response. -/
theorem trajectory_pressure (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) {ε : ℝ} {γ : ℝ → ℝ → Input S}
    (he : ∀ᶠ a in 𝓝 0, Evolution u (start r i b a) ε (γ a)) :
    Tendsto (fun a => deriv (fun t => shearReading u (shear i.val.1.val) (γ a t)) 0 / a^2)
      (𝓝[≠] 0) (𝓝 ((8/c) * Real.exp (-(5*r)))) := by
  refine (reading_pressure u h i b).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds he] with a ha
  rw [(ha.initial_rate (shear_probe (TensorForm.forward_ne i.val.1.property))).deriv]
  rfl

/-- Local existence on a common interval. Every reconstructed datum
on that interval satisfies the full ADM constraints in the chart. -/
theorem trajectory_exists (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → ℝ → Input S),
      (∀ᶠ a in 𝓝 0, Evolution u (start r i b a) ε (γ a) ∧
        ∀ t ∈ window ε, (γ a t).1 = r+t ∧
          LatticeExact.Vacuum c (u.z (γ a t)) (u.W (γ a t))) ∧
      Tendsto (fun a => deriv (fun t => shearReading u (shear i.val.1.val) (γ a t)) 0 / a^2)
        (𝓝[≠] 0) (𝓝 ((8/c) * Real.exp (-(5*r)))) := by
  obtain ⟨ε,hε,Φ,hΦ⟩ := local_family u h
  have he := (start_tendsto r i b).eventually hΦ
  refine ⟨ε,hε,fun a => Φ (start r i b a),?_,trajectory_pressure u h i b he⟩
  filter_upwards [he] with a ha
  exact ⟨ha,fun _ ht => ⟨ha.time ht,ha.vacuum (start_neutral r i b a) ht⟩⟩

/-- The wave-only chart family, allowing arbitrary finite sites, radii
and central log scales on the same branch. -/
def WaveOnly (c : ℝ) (z : Q) (π : Tensor R) : Prop :=
  ∃ (T : Finset Site) (s' : ℝ) (v : LatticeChart.Chart T s' c) (y : LatticeChart.Input T),
    v.z y = z ∧ (v.W y).P = π

theorem zero_of_waveOnly (u : Chart S s c) (d : Input S) {θ : Tensor R} (hθ : Probe θ)
    (h : WaveOnly c (u.z d) (u.W d).P) : shearReading u θ d = 0 := by
  obtain ⟨_,_,v,y,hz,hp⟩ := h
  have e : (v.W y).P = c • (volumeCovector (v.z y) 1).1 + v.P y := rfl
  rw [shearReading,← hz,← hp,e,add_sub_cancel_left,LatticeChart.Chart.P,pair_add,
    pair_rate,map_add,map_smul,hθ.field_zero,
    (v.complement y).cut θ hθ.sym hθ.trace hθ.tt.div,smul_zero,add_zero]

/-- A punctured neighborhood in time is allowed to depend on amplitude.
The strict sign applies to either sign of the branch or of the elapsed time. -/
theorem immediate_departure (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) :
    ∀ᶠ a in 𝓝[≠] (0:ℝ), ∀ (ε : ℝ) (γ : ℝ → Input S),
      Evolution u (start r i b a) ε γ →
      ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ window ε ∧
        0 < c * (shearReading u (shear i.val.1.val) (γ t) / t) ∧
        ¬WaveOnly c (u.z (γ t)) (u.W (γ t)).P := by
  have hp := (reading_pressure u h i b).const_mul c
  have hc : 0 < c * (8/c * Real.exp (-(5*r))) := by
    rw [← mul_assoc,mul_div_cancel₀ _ u.branch]
    positivity
  have hθ := shear_probe (TensorForm.forward_ne i.val.1.property)
  filter_upwards [hp.eventually (lt_mem_nhds hc),self_mem_nhdsWithin] with a ha hn ε γ he
  have h₁ : 0 < c * rate u (shear i.val.1.val) (start r i b a) := by
    change 0 < c * (rate u (shear i.val.1.val) (start r i b a) / a^2) at ha
    rw [← mul_div_assoc] at ha
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (show a ≠ 0 from hn))).mp ha
  have hm := (hasDerivAt_iff_tendsto_slope.mp (he.initial_rate hθ)).const_mul c
  filter_upwards [hm.eventually (lt_mem_nhds h₁),
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds he.start)] with t ht ht'
  rw [slope_def_field,he.initial,start_zero u r i b a hθ,sub_zero,sub_zero] at ht
  refine ⟨ht',ht,fun h₀ => ?_⟩
  rw [zero_of_waveOnly u _ hθ h₀,zero_div,mul_zero] at ht
  exact lt_irrefl _ ht

#print axioms trajectory_exists
#print axioms immediate_departure
end ADM.Quantum.TorusModuli.Response
