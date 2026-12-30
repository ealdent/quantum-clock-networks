import ExpandingEquation

/-! # A weak endpoint limit on one ray forces the vacuum sector -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator number Layer)
open HalfFock.Oscillator.Profile (Positive Solution)

theorem weak_ground {m : ℝ} (hm : m ≠ 0) {ψ : Space}
    (h : ∀ p, ⟪embed (generator m 1 p),ψ⟫_ℂ = 0) :
    ψ = ⟪embed 1,ψ⟫_ℂ • embed 1 := by
  let v := ψ - ⟪embed 1,ψ⟫_ℂ • embed 1
  have e : ⟪embed 1,v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,inner_smul_right,HalfFock.embed_inner,
      HalfFock.form_one,mul_one,sub_self]
  have k (p : P) : ⟪embed (generator m 1 p),v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,h,inner_smul_right,HalfFock.Oscillator.generator_symmetric,
      HalfFock.Oscillator.generator_vacuum,map_zero,inner_zero_right,mul_zero,sub_zero]
  have layer {i : ℕ} {p : P} (hp : Layer i p) : ⟪embed p,v⟫_ℂ = 0 := by
    by_cases hi : i = 0
    · subst i
      obtain ⟨z,rfl⟩ := HalfFock.Oscillator.ground_kernel
        (hp.eigen.trans (by rw [Nat.cast_zero,zero_smul]))
      rw [show HalfFock.lit z = z • (1:P) from by rw [← HalfFock.lit_mul,mul_one],
        map_smul,inner_smul_left,e,mul_zero]
    · have b := k p
      rw [generator,LinearMap.smul_apply,hp.eigen,map_smul,map_smul,inner_smul_left,
        inner_smul_left,Complex.conj_ofReal,map_natCast] at b
      exact (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (Complex.ofReal_ne_zero.mpr hm))).resolve_left
        (Nat.cast_ne_zero.mpr hi)
  apply sub_eq_zero.mp
  apply HalfFock.test_ext
  intro p
  obtain ⟨n,x,hx,rfl⟩ := HalfFock.Oscillator.decompose p
  change ⟪embed _,v⟫_ℂ = _
  rw [map_sum,sum_inner,inner_zero_right]
  exact Finset.sum_eq_zero (fun i _ => layer (hx i))

variable {σ : R} {m c d : ℝ} {Ψ : R → Space}

def Endpoint (Ψ : R → Space) (σ : R) (d : ℝ) :=
  ∀ p, ∃ z : ℂ, Tendsto (fun t : ℝ => ⟪embed p,Ψ (Real.exp (d*t) • σ)⟫_ℂ) atTop (𝓝 z)

theorem positive_multiple (h : Positive σ) {a : ℝ} (ha : 0 < a) : Positive (a • σ) :=
  fun x => by rw [map_smul,smul_eq_mul]; exact mul_pos ha (h x)

theorem positive_step (hc : c ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0) :
    ∃ j : ℤ, 0 < (j:ℝ)*(2*Real.pi)*c/m/d := by
  have hp : 2*Real.pi*c/m/d ≠ 0 := by positivity
  rcases hp.lt_or_gt with h|h
  · exact ⟨-1,by simpa only [Int.cast_neg,Int.cast_one,one_mul,neg_mul,neg_div] using neg_pos.mpr h⟩
  · exact ⟨1,by simpa⟩

#print axioms weak_ground
#print axioms positive_step

end ADM.Quantum.Response
