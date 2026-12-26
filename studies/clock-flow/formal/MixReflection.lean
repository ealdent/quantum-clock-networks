import ClockFlow.MixSize

/-! For a reflection the connected support has period one or two.
A square root with the same off-diagonal support always has period one. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

theorem divides_two (r : Reversible U) (c : connected U) (e : Uᴴ=U) [Nonempty I] :
    period r ∣ 2 := by
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨b,x⟩ := live r a
  have y : U a b ≠ 0 := by rw [← e]; simpa using x
  have w := (Walk.go x).append (.go y)
  have h := (loops r c a _).mp w
  norm_num at h
  exact_mod_cast h

def s : ℂ := (1+Complex.I)/2
def t : ℂ := (1-Complex.I)/2

def halfGate (U : Local I) := s • (1:Local I) + t • U

theorem halfGate_laws (r : Reversible U) (e : Uᴴ=U) :
    halfGate U * halfGate U=U ∧ Reversible (halfGate U) := by
  have d : U*U=1 := by simpa only [e] using r.1
  have a : s*s+t*t=0 := by
    unfold s t
    linear_combination Complex.I_sq / 2
  have b : s*t+t*s=1 := by
    unfold s t
    linear_combination -Complex.I_sq / 2
  have h : (halfGate U)ᴴ = t • (1 : Local I) + s • U := by
    have p : conj (2:ℂ)=2 := by rw [← one_add_one_eq_two,map_add,map_one]
    simp [halfGate,e,s,t,← starRingEnd_apply,sub_eq_add_neg,p]
  constructor
  · calc
      _ = (s*s+t*t) • (1:Local I) + (s*t+t*s) • U := by
        simp only [halfGate,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
          Matrix.one_mul,Matrix.mul_one,d]
        module
      _ = _ := by rw [a,b,zero_smul,zero_add,one_smul]
  have k : (halfGate U)ᴴ * halfGate U = 1 := by
    rw [h]
    calc
      _ = (s*t+t*s) • (1:Local I) + (s*s+t*t) • U := by
        simp only [halfGate,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
          Matrix.one_mul,Matrix.mul_one,d]
        module
      _ = _ := by rw [a,b,zero_smul,add_zero,one_smul]
  exact ⟨k,Matrix.mul_eq_one_comm.mp k⟩

omit [Fintype I] in
theorem half_diag (e : Uᴴ=U) (i : I) : halfGate U i i ≠ 0 := by
  have q := congrArg (fun V : Local I => (V i i).im) e
  simp [← starRingEnd_apply] at q
  intro z
  have a := congrArg Complex.re z
  have b := congrArg Complex.im z
  norm_num [halfGate,s,t] at a b
  linarith

omit [Fintype I] in
theorem half_edge (e : Uᴴ=U) (u : U i j ≠ 0) : halfGate U i j ≠ 0 := by
  by_cases n : i=j
  · subst i
    exact half_diag e j
  have v : t ≠ 0 := by
    intro z
    have h := congrArg Complex.re z
    norm_num [t] at h
  simpa only [halfGate,add_apply,smul_apply,smul_eq_mul,one_apply_ne n,mul_zero,zero_add]
    using mul_ne_zero v u

end ClockFlow.Mixing
