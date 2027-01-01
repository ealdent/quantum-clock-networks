import OscillatorLoop

/-! # Coherent reference readout, periodic identification and unavoidable aliasing -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two equal branches initially form the +x state. Only the second
branch undergoes the loop. Projection to +y gives this squared norm. -/
def probY (ψ ϕ : E) : ℝ := ‖(1/2:ℂ) • (ψ - Complex.I • ϕ)‖^2

def reading (θ : ℝ) := (1-Real.sin θ)/2

theorem scalar_reading {ψ : E} (hψ : ‖ψ‖ = 1) (θ : ℝ) :
    probY ψ (Complex.exp (-Complex.I*θ) • ψ) = reading θ := by
  rw [probY,smul_smul Complex.I,show ψ - (Complex.I * Complex.exp (-Complex.I * θ)) • ψ =
    (1 - Complex.I * Complex.exp (-Complex.I * θ)) • ψ by rw [sub_smul,one_smul],smul_smul,norm_smul,hψ,mul_one,Complex.sq_norm,Complex.normSq_apply,
    show -Complex.I * θ = ((-θ:ℝ):ℂ)*Complex.I by push_cast; ring,reading]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  simp
  linear_combination (Real.sin_sq_add_cos_sq θ)/4

def readPair (m τ : ℝ) :=
  (reading (Real.sin (m*τ)), reading (Real.cos (m*τ)))

theorem read_loops {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1)
    (τ : ℝ) {ψ : Space} (hψ : ‖ψ‖ = 1) :
    (probY ψ (loop m (A m f) (rotate m (τ • (1:R)) (A m f)) ψ),
     probY ψ (loop m (A m f) (rotate m (τ • (1:R)) (C m f)) ψ)) = readPair m τ := by
  rw [phase_sin hm hf,phase_cos hm hf,scalar_reading hψ,scalar_reading hψ]
  rfl

theorem reading_inj {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : reading x = reading y) : x = y := by
  have h (t : ℝ) (ht : |t| ≤ 1) : t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    constructor <;> linarith [Real.two_le_pi]
  apply Real.strictMonoOn_sin.injOn (h x hx) (h y hy)
  unfold reading at he
  linarith

theorem read_iff (m τ t : ℝ) :
    readPair m τ = readPair m t ↔ ∃ n : ℤ, m*τ = m*t + n*(2*Real.pi) := by
  constructor
  · intro he
    have hs := reading_inj (Real.abs_sin_le_one (m*τ)) (Real.abs_sin_le_one (m*t))
      (congrArg Prod.fst he)
    have hc := reading_inj (Real.abs_cos_le_one (m*τ)) (Real.abs_cos_le_one (m*t))
      (congrArg Prod.snd he)
    have hd : Real.cos (m*τ-m*t) = 1 := by
      rw [Real.cos_sub,hs,hc,←sq,←sq,Real.cos_sq_add_sin_sq]
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hd
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    rw [readPair,readPair,hn,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

theorem read_period {m : ℝ} (hm : 0 < m) (τ t : ℝ) :
    readPair m τ = readPair m t ↔ ∃ n : ℤ, τ = t + n*(2*Real.pi/m) := by
  rw [read_iff]
  apply exists_congr
  intro n
  field_simp

#print axioms scalar_reading
#print axioms read_loops
#print axioms read_period
end ADM.Quantum.HalfFock.Oscillator
