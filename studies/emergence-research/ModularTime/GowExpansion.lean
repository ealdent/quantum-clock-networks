import ModularTime.GowLimit

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
variable {u p : ℕ → ℝ} {c d : ℝ}

def cs (s t h : ℝ) := cos ((t-s)/h)
def sn (s t h : ℝ) := sin ((t-s)/h)
def guess (s t h : ℝ) := fit s⁻¹ t⁻¹ h (cs s t h) (sn s t h)

/-- Expansion along any sequence for which the unperturbed wave phase
has a limit. The inverse frequency sequence need not be integral. -/
theorem expansion (k : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (obs : ∀ n, Sample s t (u n) (p n))
    (cosine : Tendsto (fun n => cs s t (u n)) atTop (𝓝 c))
    (sine : Tendsto (fun n => sn s t (u n)) atTop (𝓝 d)) :
    Tendsto (fun n => (p n-guess s t (u n))/(u n)^6) atTop (𝓝 0) := by
  choose e f ebd fbd row using fun n =>
    (obs n).expand (c := cs s t (u n)) (d := sn s t (u n)) rfl rfl
  have g := k.prodMk_nhds (cosine.prodMk_nhds
    (sine.prodMk_nhds ((shrink k hp ebd).prodMk_nhds (shrink k hp fbd))))
  have v := ((continuous_rest s⁻¹ t⁻¹).tendsto _).comp g
  rw [rest_zero] at v
  have fd : Continuous (fun r : ℝ => det (r*s⁻¹)^2) := by
    unfold det A B C D
    fun_prop
  have du : Tendsto (fun n => det (u n*s⁻¹)^2) atTop (𝓝 1) := by
    have a := (fd.tendsto 0).comp k
    simpa only [Function.comp_def,zero_mul,show det 0=1 from by simp [det,A,B,C,D],one_pow] using a
  have h := v.div du (by norm_num)
  rw [zero_div] at h
  apply Tendsto.congr' _ h
  filter_upwards [du.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change rest s⁻¹ t⁻¹ (u n,cs s t (u n),sn s t (u n),e n/u n^6,f n/u n^6) /
    det (u n*s⁻¹)^2 = _
  rw [← normalize (hp n) (row n),mul_div_cancel_right₀ _ (ne_of_gt hn)]
  rfl

end ModularTime.Gowdy

