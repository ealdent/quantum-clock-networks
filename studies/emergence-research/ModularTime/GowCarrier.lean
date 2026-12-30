import ModularTime.GowExpansion

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

variable {u p : ℕ → ℝ} {c d : ℝ}

theorem spin (x y : ℝ) (k : Tendsto u atTop (𝓝 0))
    (cosine : Tendsto (fun n => cs s t (u n)) atTop (𝓝 c))
    (sine : Tendsto (fun n => sn s t (u n)) atTop (𝓝 d)) :
    Tendsto (fun n => rotation x y (u n) (cs s t (u n)) (sn s t (u n)))
      atTop (𝓝 (-(x^2*d^2)/4)) := by
  have f : Continuous (fun z : ℝ × ℝ × ℝ => rotation x y z.1 z.2.1 z.2.2) := by
    unfold rotation diff skew Q₀ R₀ A B residualJ residualL residualK
    fun_prop
  have r := (f.tendsto _).comp (k.prodMk_nhds (cosine.prodMk_nhds sine))
  simpa only [Function.comp_def,rotation_zero] using r

def reading (s t d : ℝ) := c₂ s⁻¹ t⁻¹ - (s⁻¹)^2*d^2/4

theorem carrier (k : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (obs : ∀ n, Sample s t (u n) (p n))
    (cosine : Tendsto (fun n => cs s t (u n)) atTop (𝓝 c))
    (sine : Tendsto (fun n => sn s t (u n)) atTop (𝓝 d)) :
    Tendsto (fun n => (p n-1)/(u n)^2) atTop (𝓝 (reading s t d)) := by
  have ex := (expansion k hp obs cosine sine).mul (k.pow 4)
  have z := (((ex.add_const (c₂ s⁻¹ t⁻¹)).add ((k.pow 2).mul_const (c₄ s⁻¹ t⁻¹))).add
    ((k.pow 4).mul_const (c₆ s⁻¹ t⁻¹))).add (spin s⁻¹ t⁻¹ k cosine sine)
  have eq : 0*(0:ℝ)^4+c₂ s⁻¹ t⁻¹+0^2*c₄ s⁻¹ t⁻¹+0^4*c₆ s⁻¹ t⁻¹+
      -((s⁻¹)^2*d^2)/4 = reading s t d := by unfold reading;ring
  rw [eq] at z
  refine z.congr (fun n => ?_)
  have w := hp n
  unfold guess fit main
  field_simp
  ring

def tick (n : ℕ) := ((n:ℝ)+1)⁻¹
theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity
theorem small_tick : Tendsto tick atTop (𝓝 0) :=
  (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (g:=fun n : ℕ => (n:ℝ)+1)
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def Spectrum (s t : ℝ) (p : ℕ → ℝ) := ∀ n, Sample s t (tick n) (p n)
def Indistinguishable (p q : ℕ → ℝ) :=
  Tendsto (fun n => (p n-q n)/(tick n)^6) atTop (𝓝 0)

theorem cs_tick (s t : ℝ) (n : ℕ) : cs s t (tick n)=cos (((n:ℝ)+1)*(t-s)) := by
  rw [cs,tick,div_inv_eq_mul,mul_comm]
theorem sn_tick (s t : ℝ) (n : ℕ) : sn s t (tick n)=sin (((n:ℝ)+1)*(t-s)) := by
  rw [sn,tick,div_inv_eq_mul,mul_comm]

end ModularTime.Gowdy

