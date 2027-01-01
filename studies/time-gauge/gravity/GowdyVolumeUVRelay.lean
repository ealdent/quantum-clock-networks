import GowdyVolumeUVTransverse
import GowdyVolumeUVOppositeBase

/-! # Alignment of two field quadratures by an exact real shear -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


/-- A real preliminary shear makes the second quadrature transverse to
the first one exactly opposite in the scaled coordinates. -/
theorem align {c d : ℂ} (hn : ‖c‖ = ‖d‖) (hd : c ≠ d) :
    ∃ h : ℝ, c * (1 - Complex.I * (h:ℂ)) + d * (1 + Complex.I * (h:ℂ)) = 0 := by
  have he : c * conj c = d * conj d := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hn]
  have hf : conj (Complex.I * (c+d)/(d-c)) = Complex.I * (c+d)/(d-c) := by
    rw [map_div₀,map_mul,Complex.conj_I,map_add,map_sub]
    have hd' : conj d - conj c ≠ 0 := by
      rw [← map_sub]
      exact (map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hd))
    rw [div_eq_div_iff hd' (sub_ne_zero.mpr (Ne.symm hd))]
    linear_combination 2 * Complex.I * he
  obtain ⟨h,hh⟩ := Complex.conj_eq_iff_real.mp hf
  refine ⟨h,?_⟩
  rw [← hh]
  have hne := sub_ne_zero.mpr (Ne.symm hd)
  field_simp
  linear_combination (d^2-c^2) * Complex.I_sq

def relay (w a b h : ℝ) (x : ℂ × ℂ) : ℂ × ℂ := transport w a b (kick h x)

theorem align_step (hd : front w a b ≠ back w a b) :
    ∃ h : ℝ, (relay w a b h (1,1)).2 = -(relay w a b h (1,1)).1 := by
  obtain ⟨h,hh⟩ := align (front_norm w a b) hd
  refine ⟨h,?_⟩
  rw [eq_neg_iff_add_eq_zero,add_comm,relay,transport_sum]
  simp only [kick]
  convert hh using 1
  ring

theorem relay_pairing (w a b h : ℝ) (x y : ℂ × ℂ) :
    conj (relay w a b h x).1 * (relay w a b h y).1 -
      conj (relay w a b h x).2 * (relay w a b h y).2 =
      conj x.1 * y.1 - conj x.2 * y.2 := by
  rw [relay,relay,transport_pairing,kick_pairing]

theorem relay_sub (w a b h : ℝ) (x : ℂ × ℂ) (z : ℂ) :
    relay w a b h (x.1-z,x.2-z) =
      ((relay w a b h x).1 - z * (relay w a b h (1,1)).1,
       (relay w a b h x).2 - z * (relay w a b h (1,1)).2) := by
  apply Prod.ext <;> simp only [relay,transport,kick] <;> ring

#print axioms align
#print axioms align_step
#print axioms relay_pairing
#print axioms relay_sub

end ADM.Gowdy.VolumeUV.Rigidity
