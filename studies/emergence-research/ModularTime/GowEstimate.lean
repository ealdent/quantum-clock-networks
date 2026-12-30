import ModularTime.GowMean

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
def scaledAverage (j : ℕ) (u : ℝ) (f : ℕ → ℝ) :=
  average (fun i => (f i-u)/(tick i)^j)

theorem estimate {f g : ℕ → ℝ} {u v : ℝ} {j k : ℕ}
    (r : k+1=2*j) (d : Summable (fun n => (f n-g n)^2/(tick n)^k))
    (l : Tendsto (fun n => (g n-u)/(tick n)^j) atTop (𝓝 v)) :
    Tendsto (scaledAverage j u f) atTop (𝓝 v) := by
  apply average_limit _ l
  refine d.congr fun n => ?_
  have p := tick_pos n
  rw [← sub_div,sub_sub_sub_cancel_right,div_pow,← pow_mul,mul_comm j 2,← r,pow_succ]
  field_simp
  rw [pow_succ (tick n) k,mul_assoc]

def signal (t : ℝ) := exp (-1/4)/(64*t^2)

theorem reference_limit (p : 0 < t) :
    Tendsto (fun n => (base t n-1)/(tick n)^2) atTop (𝓝 (-1/(8*t^2))) := by
  have l := rate_limit t
  have d := (tendsto_const_nhds (x:=(-1:ℝ))).div
    ((l.mul (l.add_const 1)).const_mul (4*t^2)) (by positivity)
  rw [show 4*t^2*(1*((1:ℝ)+1))=8*t^2 by ring] at d
  apply d.congr
  intro n
  have a := rate_pos (tick n) t
  have k := tick_pos n
  have r := rate_sq (tick n) t
  rw [q] at r
  simp only [Pi.div_apply,base,reference]
  field_simp at r ⊢
  linarith

theorem area_signal (p : 0 < t) :
    Tendsto (fun n => (fringe (base t n)-fringe 1)/(tick n)^2)
      atTop (𝓝 (signal t)) := by
  have a := (responseGain_limit (base_limit t) (tendsto_const_nhds (x:=1))).mul
    (reference_limit p)
  rw [show -exp (-1/4)/8*(-1/(8*t^2))=signal t by unfold signal; ring] at a
  refine a.congr (fun n => ?_)
  rw [← mul_div_assoc,responseGain_mul]

def estimateArea (f : ℕ → ℝ) (N : ℕ) :=
  √(exp (-1/4)/(64*scaledAverage 2 (fringe 1) f N))

theorem area_convergence {f : ℕ → ℝ} (p : 0 < t)
    (d : close f (fringe ∘ base t)) :
    Tendsto (estimateArea f) atTop (𝓝 t) := by
  have a := estimate (j:=2) (k:=3) (by decide) d (area_signal p)
  have l := ((tendsto_const_nhds (x:=exp (-1/4))).div
    (a.const_mul 64) (by unfold signal; positivity)).sqrt
  rwa [show exp (-1/4)/(64*signal t)=t^2 by unfold signal; field_simp,Real.sqrt_sq p.le] at l
end ModularTime.Gowdy

