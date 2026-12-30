import ColouredCubicGeometry

/-! # Traveling-wave creation in the existing Gaussian completion

We complexify the original real directional derivatives and creation
operators. Negative momenta and the constant wave are both included. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


private def phase (k : Label) (x : Point) : ℝ := ∑ i, (k i:ℝ) * x i
private theorem ce (k : Label) (x : Point) : eval x (cosine k) = Real.cos (phase k x) := rfl
private theorem se (k : Label) (x : Point) : eval x (sine k) = Real.sin (phase k x) := rfl

private theorem means {k : Label} (hk : k ≠ 0) :
    avg (cosine k) = 0 ∧ avg (sine k) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hn : (k i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  let d : Point := (Real.pi / (k i:ℝ)) • axis i
  have hp (x : Point) : phase k (x+d) = phase k x + Real.pi := by
    simp [phase,d,axis,mul_add,Finset.sum_add_distrib,mul_ite,mul_div_cancel₀ _ hn]
  have e : TorusSpace.translate d (cosine k) = -cosine k := by
    apply eval_ext
    intro x
    rw [eval_translate,ce,hp,Real.cos_add_pi,map_neg,ce]
  have f : TorusSpace.translate d (sine k) = -sine k := by
    apply eval_ext
    intro x
    rw [eval_translate,se,hp,Real.sin_add_pi,map_neg,se]
  have he := avg_translate d (cosine k)
  have hf := avg_translate d (sine k)
  rw [e,map_neg] at he
  rw [f,map_neg] at hf
  constructor <;> linarith

def kr {ι : Type*} (i j : ι) : ℂ := if i = j then 1 else 0

theorem plane_inner (k l : Label) :
    B (cosine l) (cosine k) + B (sine l) (sine k) +
    Complex.I * (B (sine l) (cosine k) - B (cosine l) (sine k)) = kr k l := by
  have e : cosine (l-k) = cosine l * cosine k + sine l * sine k := by
    apply eval_ext
    intro x
    simp [phase,ce,se,sub_mul,Finset.sum_sub_distrib,Real.cos_sub]
  have h : sine (l-k) = sine l * cosine k - cosine l * sine k := by
    apply eval_ext
    intro x
    simp [phase,ce,se,sub_mul,Finset.sum_sub_distrib,Real.sin_sub]
  unfold B
  rw [←Complex.ofReal_add,←Complex.ofReal_sub,←map_add,←map_sub,←e,←h]
  by_cases hl : k = l
  · have c : cosine 0 = 1 := by apply eval_ext; intro x; simp [ce,phase]
    have s : sine 0 = 0 := by apply eval_ext; intro x; simp [se,phase]
    simp [hl,c,s,avg_one,kr]
  · obtain ⟨c,s⟩ := means (sub_ne_zero.mpr (Ne.symm hl))
    simp [c,s,kr,hl]

def create (k : Label) : Module.End ℂ P := rise (cosine k) + Complex.I • rise (sine k)
def lower (k : Label) : Module.End ℂ P := d (cosine k) - Complex.I • d (sine k)

theorem create_form (k : Label) (p q : P) : form (create k p) q = form p (lower k q) := by
  rw [create,lower,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,
    rise_form,rise_form,map_sub,map_smul,Complex.conj_I,neg_smul,sub_eq_add_neg]

theorem lower_one (k : Label) : lower k 1 = 0 := by
  simp [lower,d_one]

theorem lower_create (k l : Label) (p : P) :
    lower k (create l p) = kr k l • p + create l (lower k p) := by
  have i (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
    rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]
  rw [←plane_inner]
  simp only [create,lower,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_smul,map_sub,Oscillator.cross,smul_add,smul_sub,add_smul,sub_smul,
    smul_smul,mul_sub,Complex.I_mul_I,neg_smul,one_smul,i]
  abel

/-- Ordered three-particle momentum ket. Repeated labels are allowed. -/
def ket (p : Pair) : Space := embed (create p.1 (create p.2 (create (last p) 1)))

theorem ket_pair (p q : Pair) :
    ⟪ket p,ket q⟫_ℂ =
      kr p.1 q.1 * (kr p.2 q.2 * kr (last p) (last q) + kr p.2 (last q) * kr (last p) q.2) +
      kr p.1 q.2 * (kr p.2 q.1 * kr (last p) (last q) + kr p.2 (last q) * kr (last p) q.1) +
      kr p.1 (last q) * (kr p.2 q.1 * kr (last p) q.2 + kr p.2 q.2 * kr (last p) q.1) := by
  rw [ket,ket,embed_inner,create_form,create_form,create_form]
  simp only [lower_create,lower_one,map_zero,add_zero,map_smul,map_add,smul_eq_mul,form_one]
  ring

#print axioms plane_inner
#print axioms create_form
#print axioms lower_create
#print axioms ket_pair
end ADM.Quantum.HalfFock.ColouredCubic
