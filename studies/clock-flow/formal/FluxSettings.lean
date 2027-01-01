import ClockFlow.FluxRotation

/-! For a fixed central ray P, the two complete settings consist
of P, X s and Y (!s). The equal-weight comparisons cross settings. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix

def sign (s : Bool) : ℝ := if s then 1 else -1
def blend (s : Bool) : Three → ℂ := fun i => 2*v i + sign s * conj (v i)
def X (s : Bool) := beam 15 (blend s)
def Y (s : Bool) := beam 15 (bar (blend s))

theorem P_ray : Ray P := by
  refine ⟨3,one,by norm_num,?_,rfl⟩
  simp [bracket,one]

theorem v_ray : Ray Q := by
  rw [← turn_P]
  exact turn_ray P_ray

theorem base_pair : Pair P Q :=
  ⟨P_ray,v_ray,orthogonal 3 3 (by simpa [bracket,one] using vsum)⟩

theorem conj_sq (i : Three) : conj (v i)*conj (v i) = v i := by
  rw [← map_mul,vsq,starRingEnd_apply,starRingEnd_apply,star_star]

theorem blend_norm (s : Bool) (i : Three) :
    conj (blend s i)*blend s i = 5 + 2*sign s*(v i+conj (v i)) := by
  simp only [blend,map_add,map_mul,map_ofNat,starRingEnd_apply,
    star_star]
  calc
    _ = 5*(v i * conj (v i)) + 2*sign s*(conj (v i)*conj (v i)+v i*v i) := by
      cases s <;> simp [sign] <;> ring
    _ = _ := by rw [vun,conj_sq,vsq,mul_one]; rfl

theorem blend_length (s : Bool) : bracket (blend s) (blend s) = 15 := by
  simp only [bracket,blend_norm,sum_add_distrib,← mul_sum,vsum,vbar]
  norm_num [Three]

theorem blend_sum (s : Bool) : ∑ i, blend s i = 0 := by
  simp [blend,sum_add_distrib,← mul_sum,vsum,vbar]

theorem X_pair (s : Bool) : Pair P (X s) := by
  refine ⟨P_ray,⟨15,blend s,by norm_num,?_,rfl⟩,orthogonal 3 15 ?_⟩
  · simpa using blend_length s
  simpa [bracket,one] using blend_sum s

theorem Y_pair (s : Bool) : Pair P (Y s) := by
  refine ⟨P_ray,⟨15,bar (blend s),by norm_num,?_,rfl⟩,orthogonal 3 15 ?_⟩
  · rw [bracket,show (∑ i, conj (bar (blend s) i) * bar (blend s) i) =
        bracket (blend s) (blend s) by
      apply sum_congr rfl
      intro i _
      simp [bar,mul_comm],blend_length]
    norm_num
  simp [bracket,one,bar,← map_sum,blend_sum]

theorem complete (s : Bool) : Pair (X s) (Y (!s)) := by
  refine ⟨(X_pair s).2.1,(Y_pair (!s)).2.1,orthogonal 15 15 ?_⟩
  have h (i : Three) : conj (blend s i) * bar (blend (!s)) i = 4*v i-conj (v i) := by
    calc
      _ = 4*(conj (v i)*conj (v i)) - v i*v i := by
        cases s <;> simp [blend,bar,sign,map_ofNat] <;> ring
      _ = _ := by rw [conj_sq,vsq]
  simp [bracket,h,sum_sub_distrib,← mul_sum,vsum,vbar]

theorem Y_conj (s : Bool) (i j : Three) : Y s i j = conj (X s i j) := by
  simp [Y,X,beam_entry,bar,map_ofNat]

theorem R_conj (i j : Three) : R i j = conj (Q i j) := by
  simp [R,Q,beam_entry,bar,map_ofNat]

theorem contrast (s : Bool) : X s - Y s = (3/5:ℝ) • (Q-R) := by
  ext i j : 1
  rw [sub_apply,smul_apply,sub_apply,Y_conj,R_conj]
  cases s <;> simp [X,Q,beam_entry,blend,sign,Complex.real_smul,map_ofNat] <;> ring

end ClockFlow.Flux
