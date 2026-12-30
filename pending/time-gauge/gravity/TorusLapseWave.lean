import TorusLapseRecord

/-! # Explicit generators with bounded derivatives for each space-parameter mode -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeExact (center)
open LatticeTT (phase_quarter cosine_quarter longitudinal)

def wave (a : Term E) (u : Vec ℝ) (b r : ℝ) : Data E :=
  (fun s => b • sine a.p (a.n s+a.r+r),
   fun s j => (-u j) • cosine a.p (a.n s+a.r+r))

theorem deriv_wave (a : Term E) (u : Vec ℝ) (b r : ℝ) (s : E) (i j : I) :
    chart.d i ((wave a u b r).2 s j) =
      (u j * (a.p i:ℝ)) • sine a.p (a.n s+a.r+r) := by
  simp only [wave,Derivation.map_smul,LatticeTT.d_cosine,smul_smul,neg_mul_neg]

theorem wave_flat (a : Term E) (u : Vec ℝ) (b r : ℝ) (s : E) :
    flatPart (wave a u b r) s = tensor a.p (removed a.p u b) (a.n s+a.r+r) := by
  funext i j
  rw [flat_entry,deriv_wave,deriv_wave]
  apply eval_ext
  intro x
  by_cases he : i = j <;>
    simp [tensor,removed,longitudinal,wave,delta,he,smul_eq_mul] <;> ring

theorem cost_sine (a : Term E) (r b : ℝ) :
    Cost (fun s => b • sine a.p (a.n s+a.r+r)) (|b| * Real.exp (‖a.n‖ + a.size)) := by
  let t : Term E := ⟨a.n,a.p,a.r+r,b⟩
  have he : (fun s => b • sine a.p (a.n s+a.r+r)) = t.value := by
    funext s
    rw [add_assoc]; rfl
  rw [he]
  exact Fits.single t

theorem wave_budget {a : Term E} {u : Vec ℝ} {b m : ℝ} (h : Record a.p u b m) (r : ℝ) :
    Budget (wave a u b r) (m * Real.exp (‖a.n‖ + a.size)) := by
  refine ⟨(cost_sine a r b).mono (mul_le_mul_of_nonneg_right h.scalar (Real.exp_pos _).le),
    ?_,?_,?_⟩
  · intro j
    change Cost (fun s => (-u j) • cosine a.p (a.n s+a.r+r)) _
    simp_rw [← phase_quarter,add_assoc (a.n _ + a.r) r]
    refine (cost_sine a _ _).mono ?_
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right (h.shift j) (Real.exp_pos _).le
  · intro i j
    simp_rw [deriv_wave]
    exact (cost_sine a _ _).mono (mul_le_mul_of_nonneg_right (h.der i j) (Real.exp_pos _).le)
  · intro s j
    by_cases hp : a.p = 0
    · simp [wave,h.mean hp]
    · simp only [wave,← phase_quarter,map_smul,LatticeLift.mean_sine hp,smul_zero]

theorem scalar_wave (a : Term E) :
    ∃ v : Data E, Budget v a.mass ∧ projection v = (a.value,0) := by
  obtain ⟨u,b,h,ht,hv⟩ := scalar_record a.p a.c
  refine ⟨wave a u b 0,wave_budget (a := a) h 0,Prod.ext ?_ ?_⟩
  · funext s
    change pair delta (flatPart (wave a u b 0) s) = a.value s
    rw [wave_flat,add_zero,tensor_trace,ht]; rfl
  · funext j s
    change divT chart (flatPart (wave a u b 0) s) j = 0
    rw [wave_flat,tensor_div,hv,Pi.zero_apply,zero_smul]

theorem vector_wave (a : Term E) (l : I) :
    ∃ v : Data E, Budget v (5 * a.light) ∧
      projection v = (0,entry l (fun s => center (a.value s))) := by
  by_cases hp : a.p = 0
  · refine ⟨0,Budget.zero.mono (mul_nonneg (by norm_num) a.light_nonneg),?_⟩
    rw [map_zero]
    apply Prod.ext
    · rfl
    funext j s
    by_cases hj : j=l <;> simp [entry,hj,center_zero a hp]
  obtain ⟨u,b,h,ht,hv⟩ := vector_record hp (-a.c) l
  refine ⟨wave a u b (Real.pi/2),?_,Prod.ext ?_ ?_⟩
  · have h' := wave_budget (a := a) h (Real.pi/2)
    rw [abs_neg,div_mul_eq_mul_div,mul_assoc,← mul_div_assoc'] at h'
    exact h'
  · funext s
    change pair delta (flatPart (wave a u b (Real.pi/2)) s) = 0
    rw [wave_flat,tensor_trace,ht,zero_smul]
  · funext j s
    change divT chart (flatPart (wave a u b (Real.pi/2)) s) j =
      entry l (fun s => center (a.value s)) j s
    rw [wave_flat,tensor_div,hv,cosine_quarter]
    by_cases hj : j=l <;>
      simp [hj,entry,center,Term.value,LatticeLift.mean_sine hp]

#print axioms scalar_wave
#print axioms vector_wave
end ADM.Quantum.TorusLapse
