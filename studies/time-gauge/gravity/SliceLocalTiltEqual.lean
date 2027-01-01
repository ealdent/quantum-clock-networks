import SliceLocalTiltRigidity

/-! # Coincident normals give no additional centered-test condition -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

private theorem same_near (hf : z ∈ f.dom) (hg : z ∈ g.dom) (hn : f.n z = g.n z)
    (hm : f.g z.1 = g.g z.1) :
    ∀ᶠ w in 𝓝 z, w.1 = z.1 → f.n w = g.n w := by
  have hne : f.n z + g.n z ≠ 0 := by
    intro he
    have hd := congrArg (f.g z.1 (f.n z)) he
    rw [map_add,← hn,f.unit z hf,map_zero] at hd
    linarith
  have ht := ((f.smoothAt hf).continuousAt.add (g.smoothAt hg).continuousAt).eventually
    (eventually_ne_nhds hne)
  filter_upwards [ht,f.isOpen.eventually_mem hf,g.isOpen.eventually_mem hg] with w hw hwf hwg
  intro he
  by_contra hb
  exact hw (by rw [opposite hwf hwg (by rw [he,hm]) hb,add_neg_cancel])

theorem Acts.same_still (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hh : h ≠ 0)
    (hn : (F false).n (jet R 0) = (F true).n (jet R 0)) (m : V →L[ℝ] ℝ) (v : E) :
    let Φ := centered F i₀ R m v
    Still (K Φ - oneGen F i₀ (weights (Q (jet R 0))) h Φ) R := by
  have hx : (0:X) ∈ site := by simp [site]
  have hz : jet R 0 ∈ Multi.common F := hg.mem hx
  by_cases hm : (F false).g (jet R 0).1 = (F true).g (jet R 0).1
  · intro Φ d hd h₀
    have hline := Plot.line hg.regular hd 0
    have hj := Deformation.jet_line_deriv ((hg.regular.smoothAt hx).differentiableAt (by simp))
      ((hd.smoothAt hx).differentiableAt (by simp))
    have ht : Tendsto (fun t => jet (line R d t) 0) (𝓝 0) (𝓝 (jet R 0)) := by
      simpa using hj.continuousAt.tendsto
    have he : (fun t => (K Φ - oneGen F i₀ (weights (Q (jet R 0))) h Φ).val (line R d t)) =ᶠ[𝓝 0]
        fun _ => (0:E) := by
      filter_upwards [hline.eventually_good (f:=Multi.chart F i₀) (by simpa using hg),
        ht.eventually (same_near (hz false) (hz true) hn hm)] with t ht' heq
      have hur : line R d t 0 = R 0 := by simp [line_apply,h₀]
      refine (ha.difference ht' hur m v).trans ?_
      rw [heq hur,sub_self,zero_smul]
    rw [vary,he.deriv_eq,deriv_const']
  · apply ha.still hg (congrArg m hn) v
    exact (ha.smooth_weight hz (.inl hm) hh v).continuousAt.comp
      (f:=fun N : J => (R 0,N)) (continuousAt_const.prodMk_nhds continuousAt_id)

private theorem same_twice (hg : Good (Multi.chart F i₀) site R) (p : Bool → Op E) (h : ℝ)
    (he : ∀ A, Good (Multi.chart F i₀) site A → Φ.val A = (2:ℂ) • Ψ.val A) :
    (oneGen F i₀ p h Φ).val R = (2:ℂ) • (oneGen F i₀ p h Ψ).val R := by
  rw [one_congr (Φ:=Φ) (Ψ:=(2:ℂ) • Ψ) hg p h he,map_smul]
  rfl

theorem Acts.same_exact (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hh : h ≠ 0)
    (hn : (F false).n (jet R 0) = (F true).n (jet R 0)) (m : V →L[ℝ] ℝ) (v : E) :
    let Φ := centered F i₀ R m v
    let p := weights (Q (jet R 0))
    ((K*L-L*K) Φ).val R = (Multi.raised F i₀ p h (regular_one site) (regular_zero site)
      (regular_pulse site (k,false)) (regular_zero site) Φ).val R := by
  intro Φ p
  let J := oneGen F i₀ p h
  let M := pulseGen F i₀ p h k
  have hr : ∀ l, response (F false) (F true) (jet R 0) l = 0 := by
    intro l
    have hz : jet R 0 ∈ Multi.common F := hg.mem (x:=0) (by simp [site])
    have hr₀ : Sample.Binary.ratio (F false) (F true) (jet R 0) = 1 := by
      rw [Sample.Binary.ratio,← hn,(F false).unit _ (hz false),neg_neg]
    have hr₁ : Sample.Binary.ratio (F true) (F false) (jet R 0) = 1 := by
      rw [Sample.Binary.ratio,hn,(F true).unit _ (hz true),neg_neg]
    simp [response,hr₀,hr₁]
  have ht := Multi.anomaly_probe F i₀ h (Q (jet R 0)) hg (x:=0) (by simp [site])
    (regular_pulse site (k,false)) m v
  rw [Multi.anomaly,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,hr,
    map_zero,map_zero,Complex.ofReal_zero,zero_smul,smul_zero,neg_zero,sub_eq_zero] at ht
  refine Eq.trans (b:=((J*M-M*J) Φ).val R) ?_ ht
  have hp : ∀ A, Fixed Φ A := centered_fixed F i₀ R m v
  have h₁ : ∀ A, Good (Multi.chart F i₀) site A → (L Φ).val A = (2:ℂ) • (K Φ).val A :=
    fun A hA => ha.on_event hA (hp A)
  have h₂ : ∀ A, Good (Multi.chart F i₀) site A → (M Φ).val A = (2:ℂ) • (J Φ).val A :=
    fun A hA => (hp A).pulse hA p h k
  have h₃ : (M (K Φ - J Φ)).val R = (2:ℂ) • (J (K Φ - J Φ)).val R :=
    (ha.same_still hg hh hn m v).pulse hg p h k
  simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,smul_sub] at h₃
  have he₁ : (J (L Φ)).val R = (2:ℂ) • (J (K Φ)).val R := same_twice hg p h h₁
  have he₂ : (J (M Φ)).val R = (2:ℂ) • (J (J Φ)).val R := same_twice hg p h h₂
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply]
  rw [ha.unit (L Φ) R hg,ha.pulse (K Φ) R hg,h₁ R hg,map_smul,add_sub_add_right_eq_sub]
  change (J (L Φ)).val R - (M (K Φ)).val R = _
  rw [he₁,he₂,eq_add_of_sub_eq h₃]
  abel

#print axioms Acts.same_still
#print axioms Acts.same_exact
end ADM.Slice.Local.Slope
