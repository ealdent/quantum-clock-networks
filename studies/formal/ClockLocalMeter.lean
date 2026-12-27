import Formal.ClockProbeSignal

/-!
The physical effect is defined on all clock configurations. It
uses rows at three sites and the four consecutive bond colors that
touch them. Evaluate its two building blocks on the clock modes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

def nearbyMeter (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] : Meter n (Basis n q) where
  effect := localForm
  adjoint t u v := by
    simp only [localForm,map_div₀,map_add,dual,detector_adjoint,map_natCast,Complex.conj_ofReal]
  linear t u v w a b := by
    simp only [localForm,linear_dot,detector_linear]; ring
  nonneg := local_positive
  total u v := by
    simp only [localForm,← sum_div,sum_add_distrib,detector_sum,zero_div,add_zero,
      sum_const,card_univ,nsmul_eq_mul,ZMod.card]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

variable (u v : Wave n q)
theorem spectral_exchange (r s : ℝ) (a : H u = (r:ℂ) • u) (b : H v = (s:ℂ) • v) :
    exchange u v = ↑(s-r) * siteForm u v := by
  rw [exchange,a,b,siteForm,siteForm]
  have k : filterSite ((s:ℂ) • v) = fun x => (s:ℂ) * (filterSite v x) := by
    funext x; simp only [filterSite,Pi.smul_apply,smul_eq_mul]; ring
  have t : dot ((r:ℂ) • u) (filterSite v) = (r:ℂ)*siteForm u v := by
    rw [← dual]
    change conj (dot (filterSite v) (fun x => ↑r*u x)) = _
    rw [scaled_dot,map_mul,Complex.conj_ofReal,dual]; rfl
  rw [k,scaled_dot,t,Complex.ofReal_sub,sub_mul]; rfl

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem site_reduction (g : Point n q → ℂ) :
    siteForm (pack g) v = reduced 0 (pack g) v := by
  rw [siteForm,dot,reduced]
  refine sum_congr rfl fun x _ => ?_
  by_cases d : Wall.Legal (rule n) x
  · obtain ⟨t,h,_⟩ := d
    have z : Wall.broken x.1 0 ↔ located 0 x := by
      rw [← Wall.mem_walls,h,mem_singleton,located,h,singleton_inj,eq_comm]
    simp only [filterSite,mark,z]
    split <;> simp
  simp [outside e _ d]

theorem rest_probe :
    centered (rest n q) (rest n q) = 0 ∧ exchange (rest n q) (rest n q) = 0 := by
  have k : H (rest n q) = ((1:ℝ):ℂ) • rest n q := by
    rw [Complex.ofReal_one,one_smul]; exact (stationary e).1
  rw [centered,dot_self,(stationary e).2,Complex.ofReal_one,spectral_exchange _ _ 1 1 k k,
    sub_self,Complex.ofReal_zero,zero_mul]
  have d := site_reduction (rest n q) e (pattern plain (fun _ => constant n))
  rw [show siteForm (rest n q) (rest n q) = _ from d.trans (rest_at 0 e),sub_self]
  exact ⟨rfl,rfl⟩

theorem motion_probe :
    centered (travel b n q) (travel b n q) = 0 ∧
    exchange (travel b n q) (travel b n q) = 0 := by
  have k : H (travel b n q) = (↑(1+spacing n:ℝ):ℂ) • travel b n q := by
    rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1
  have d := site_reduction (travel b n q) e (pattern (tone b) (profile n (baseRate n)))
  rw [centered,dot_self,(traveling b e).2,Complex.ofReal_one,spectral_exchange _ _ _ _ k k,
    sub_self,Complex.ofReal_zero,zero_mul,
    show siteForm (travel b n q) (travel b n q) = _ from d.trans (travel_at b 0 e),sub_self]
  exact ⟨rfl,rfl⟩

theorem cross_probe :
    centered (rest n q) (travel b n q) = (amplitude n:ℂ)/n ∧
    exchange (rest n q) (travel b n q) = ↑(spacing n)*((amplitude n:ℂ)/n) := by
  have d : siteForm (rest n q) (travel b n q) = (amplitude n:ℂ)/n := by
    have k := site_reduction (travel b n q) e (pattern plain (fun _ => constant n))
    exact k.trans (by rw [show pack _ = rest n q from rfl,overlap_at b 0 e,phase_zero,mul_one])
  rw [centered,orthogonal b e,zero_div,sub_zero,spectral_exchange _ _ 1 (1+spacing n)
    (by rw [Complex.ofReal_one,one_smul]; exact (stationary e).1)
    (by rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1),add_sub_cancel_left,d]
  exact ⟨rfl,rfl⟩

end ClockNetwork.Resonance
