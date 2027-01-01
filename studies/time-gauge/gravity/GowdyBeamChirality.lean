import GowdyBeamDirection

/-! # Measured directional energy, charge and the escaping null stress -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (low high K K_pos K_gt J)
open Set

variable {A d : ℝ}

theorem low_bound (A d : ℝ) (t : Time) :
    ∃ C : ℝ, ∀ᶠ _h in small, ∀ x ∈ Icc 0 circumference, |angle (low A).q d t x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    ((angle_cont (low A).smooth_q d t).abs.continuousOn (s:=Icc 0 circumference))
  exact ⟨C,Eventually.of_forall fun _ x hx => hC (mem_image_of_mem _ hx)⟩

theorem high_bound (A d : ℝ) (t : Time) :
    ∃ C : ℝ, ∀ᶠ h in small, ∀ x ∈ Icc 0 circumference, |angle (high A (idx h)).q d t x| ≤ C := by
  let f := fun y : Defect.Sample =>
    Real.sqrt Real.pi * Real.sqrt t.val * (dt (high A y.1).q y.2 + d * dx (high A y.1).q y.2)
  have hb : ∀ z : Defect.Point, 0 < z.1 → Defect.Bdd z f := by
    intro z hz
    obtain ⟨_,hp,hu,_⟩ := Defect.high_bounds A hz
    have hi := Defect.Bdd.of_limit ((Defect.at_time z).inv₀ hz.ne')
    refine ((Defect.Bdd.const z (Real.sqrt Real.pi * Real.sqrt t.val)).mul (((hp.mul hi).add ((Defect.Bdd.const z d).mul hu)))).congr ?_
    filter_upwards [Defect.positive hz] with y hy
    unfold f
    rw [Defect.Pair.dt_q _ hy,Defect.Pair.dx_q,div_eq_mul_inv]

  have hc : IsCompact ((fun x => (t.val,x)) '' Icc 0 circumference) :=
    isCompact_Icc.image (by fun_prop)
  have hd : (fun x => (t.val,x)) '' Icc 0 circumference ⊆ halfPlane := by
    rintro _ ⟨x,_,rfl⟩
    exact t.property
  obtain ⟨C,hC⟩ := Defect.Bdd.compact hb hc hd
  refine ⟨C,(idx_limit.eventually hC).mono fun h hh x hx => ?_⟩
  exact hh (t.val,x) ⟨x,hx,rfl⟩

theorem low_response (ha : 0 < A) (hd : d^2 = 1) (t : Time) :
    Tendsto (fun h => read h 0 d t (ψ A h t)) small
      (𝓝 (branchMean (low A).q d t)) :=
  tendsto_sub_nhds_zero_iff.mp
    (read_difference ha t hd (fun _ => 0) (fun _ => 1) (fun _ => low A)
      (fun h => low_freq.le.trans (wave_gt h).le) (low_rep A) (low_bound A d t))

theorem high_response (ha : 0 < A) (hd : d^2 = 1) (t : Time) :
    Tendsto (fun h => read h (idx h+1) d t (ψ A h t)) small (𝓝 ((1-d)*J A)) := by
  have he := read_difference ha t hd (fun h => idx h+1) wave (fun h => high A (idx h))
    (fun h => (high_freq _).le) (high_rep A) (high_bound A d t)

  have h₁ := ((Defect.escaping_energy A t.property t.property).tendsto_at
      (left_mem_uIcc (a:=t.val) (b:=t.val))).comp idx_limit
  have h₂ : Tendsto (fun h => branchMean (high A (idx h)).q d t) small
      (𝓝 ((1-d)*J A)) := by
    simp only [branchMean,Defect.high_charge A _ t.property,circumference]
    rw [show (1-d)*J A = (2*Real.pi*J A+d*(-(2*Real.pi*J A))) / (2*Real.pi) by
      field_simp;ring]
    exact (h₁.add_const _).div_const _
  simpa only [sub_add_cancel,zero_add] using he.add h₂

def energyRead (h : ℝ) (i : ℕ) (t : Time) (x : fixed) :=
  (read h i 1 t x + read h i (-1) t x)/2
def fluxRead (h : ℝ) (i : ℕ) (t : Time) (x : fixed) :=
  (read h i 1 t x - read h i (-1) t x)/2

theorem low_energy (ha : 0 < A) (t : Time) :
    Tendsto (fun h => energyRead h 0 t (ψ A h t)) small
      (𝓝 (total (energy (low A).q) t.val 0 / circumference)) := by
  have he := ((low_response ha (by norm_num : (1:ℝ)^2 = 1) t).add
    (low_response ha (by norm_num : (-1:ℝ)^2 = 1) t)).div_const 2
  unfold branchMean at he
  convert he using 2
  ring

theorem low_flux (ha : 0 < A) (t : Time) :
    Tendsto (fun h => fluxRead h 0 t (ψ A h t)) small (𝓝 (J A)) := by
  have he := ((low_response ha (by norm_num : (1:ℝ)^2 = 1) t).sub
    (low_response ha (by norm_num : (-1:ℝ)^2 = 1) t)).div_const 2
  simp only [branchMean,Defect.low_charge A t.property,circumference] at he
  convert he using 2
  field_simp
  ring

theorem high_energy (ha : 0 < A) (t : Time) :
    Tendsto (fun h => energyRead h (idx h+1) t (ψ A h t)) small (𝓝 (J A)) := by
  convert ((high_response ha (by norm_num : (1:ℝ)^2 = 1) t).add
    (high_response ha (by norm_num : (-1:ℝ)^2 = 1) t)).div_const 2 using 2
  ring

theorem high_flux (ha : 0 < A) (t : Time) :
    Tendsto (fun h => fluxRead h (idx h+1) t (ψ A h t)) small (𝓝 (-J A)) := by
  convert ((high_response ha (by norm_num : (1:ℝ)^2 = 1) t).sub
    (high_response ha (by norm_num : (-1:ℝ)^2 = 1) t)).div_const 2 using 2
  ring

#print axioms low_response
#print axioms high_response
#print axioms low_flux
#print axioms high_energy
#print axioms high_flux

end ADM.Gowdy.Beam
