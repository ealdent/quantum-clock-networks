import TorusHomogeneous

/-! # Homogeneous momentum force from the ADM energy variation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusModuli.Hamilton.Force (normalPart)

private theorem lowered_pair {q P A : Tensor R} (hq : Sym q) (hp : Sym P) (ha : Sym A) :
    pair P (loweredChange q P A 0) = 2 * pair A (ADM.both P q) := by
  rw [loweredChange,zero_act,zero_add,pair_add,ADM.both_act,sym_transpose hp]
  have h₁ : pair P (act A (act P (transpose q))) = pair A (act P (act q P)) := by
    rw [pair_act_right,transpose_act,transpose_transpose,sym_transpose hp,pair_comm]
  have h₂ : pair P (act q (act P (transpose A))) = pair A (act P (act q P)) := by
    rw [pair_act,pair_act,sym_transpose hq,sym_transpose hp,sym_transpose ha,pair_comm]
  rw [h₁,h₂,two_mul]

theorem spatial_flat {z : Q} (hq : ∀ x, LatticeChart.shifted x (g z).q = (g z).q) :
    ricci chart (g z).G = 0 := by
  have hq' (i j l : I) : chart.d l ((g z).q i j) = 0 := by
    rw [LatticeChart.constant_entry (fun v => (hq v).symm) i j,Derivation.map_smul,
      Derivation.map_one_eq_zero,smul_zero]
  have hg : (g z).G = 0 := by
    change levi chart (g z).q (g z).b = 0
    funext i j k
    simp [levi,firstKind,hq']
  rw [hg]
  funext i j
  simp [ricci,jac,dT,trace,diag,slice,zero_act,Finset.sum_apply]

variable (G : Metric chart) (w : ADM.State R) (Λ : ℝ)

/-- Two normal contributions lower the kinetic and potential terms. -/
def piRate (N : R) : Tensor R :=
  N • ((-2 * G.w) • (ADM.both w.P G.q - (half R * G.tau w) • w.P)
    - (2 * constR R Λ * G.v) • G.b)

theorem piRate_sym (N : R) : Sym (piRate G w Λ N) := by
  intro i j
  simp only [piRate,Pi.smul_apply,Pi.sub_apply,both_sym _ G.sq i j,w.sym i j,G.sb i j]

theorem flat_energy (hr : ricci chart G.G = 0)
    (hφ : w.φ = 0) (hρ : w.ρ = 0) (hV : w.V = 0) (he : G.energy w (minimal Λ) = 0) :
    G.w * G.kinetic w (minimal Λ) = -(2 * constR R Λ * G.v) := by
  have hz : outer (grad chart w.φ) (grad chart w.φ) = 0 := by
    funext i j
    simp [outer,grad,hφ]
  simp only [Metric.energy,Metric.ric,hr,hV,Metric.normGrad,hz,pair_zero,hρ,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,show (minimal Λ).Λ = Λ from rfl] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (congrArg Neg.neg (mul_comm _ _))

theorem flat_local {A : Tensor R} (ha : Sym A) (hr : ricci chart G.G = 0)
    (hφ : w.φ = 0) (hρ : w.ρ = 0) (hV : w.V = 0) (he : G.energy w (minimal Λ) = 0) :
    G.localPart w (minimal Λ) (ADM.both G.b A) 0 0 0 =
      2 * G.w * (pair A (ADM.both w.P G.q) - half R * G.tau w * pair A w.P)
        + 2 * constR R Λ * G.v * pair A G.b := by
  have hz : outer (grad chart w.φ) (grad chart w.φ) = 0 := by
    funext i j
    simp [outer,grad,hφ]
  have hB : pair G.q (ADM.both G.b A) = pair A G.b := by
    rw [pair_both _ _ _ G.sb,both_act,sym_transpose G.sb,← act_assoc,G.inverse,delta_act]
  have hh : (2:R)*constR R (minimal Λ).lam = 1 := two_half
  have hL : (minimal Λ).Λ = Λ := rfl
  simp only [Metric.localPart,Metric.dK,Metric.ric,hr,hV,Metric.normGrad,hz,pair_zero,hρ,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,hL,zero_pair,zero_add,hh,
    one_mul,both_cancel _ _ G.reverse,lowered_pair G.sq w.sym ha,Metric.dw,Metric.dv,hB]
  have hf := flat_energy G w Λ hr hφ hρ hV he
  apply eval_ext
  intro x
  have hf' := congrArg (eval x) hf
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,show eval x (half R) = 1/2 from rfl]
    at hf' ⊢
  linear_combination -(eval x (pair A G.b))/2 * hf'

#print axioms spatial_flat
#print axioms flat_local

theorem flat_force {A : Tensor R} (ha : Sym A) (hr : ricci chart G.G = 0)
    (hφ : w.φ = 0) (hρ : w.ρ = 0) (hV : w.V = 0) (he : G.energy w (minimal Λ) = 0)
    {N : R} (hn : grad chart N = 0) :
    avg (pair (piRate G w Λ N) A) = -normalPart G w (minimal Λ) N A := by
  have hs := G.first_smeared w (minimal Λ) integral N (ADM.both G.b A) 0
  have h0 : grad chart 0 = 0 := by funext i; simp [grad]
  have hd (V : Vec R) : dot (0:Vec R) V = 0 := by simp [dot]
  simp only [integral,hn,h0,hd,mul_zero,add_zero,flat_local G w Λ ha hr hφ hρ hV he] at hs
  rw [normalPart,hs,← map_neg]
  apply congrArg avg
  rw [piRate,pair_comm,pair_mul,pair_sub,pair_mul,pair_sub,pair_mul,pair_mul]
  ring

#print axioms flat_force

variable {b : Gauge u} {γ : ℝ → State} {t : ℝ}
open TorusModuli.Hamilton.Force (sym_jet)
open EinsteinKinetic (MatJet)
open LatticeLift LatticeReduced

private theorem transport_zero (P : Tensor R) : ADM.momentumRate chart 0 P = 0 := by
  funext i j
  simp [ADM.momentumRate,up,flow,Electric.Chart.div,Electric.Chart.dir,
    act,jac,transpose]

theorem actual_piRate (h : ADMAt b γ t) (hp : Pure (γ t)) :
    physicalRate b (γ t) =
      piRate (g (u.z (γ t))) (u.W (γ t)) (3*c^2/16) (b.N (γ t)) := by
  obtain ⟨hn,hx⟩ := hp.gauge h.inside b
  have hg : grad chart (b.N (γ t)) = 0 := by
    funext i
    rw [hn,grad,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]
    rfl
  have hr := spatial_flat (z := u.z (γ t)) (hp.metric_shift h.inside)
  let F := piRate (g (u.z (γ t))) (u.W (γ t)) (3*c^2/16) (b.N (γ t))
  have he (A : Tensor R) (ha : Sym A) :
      avg (pair (physicalRate b (γ t)) A) = avg (pair F A) := by
    have ht := h.physical_balance ha
    rw [hx,transport_zero,zero_pair,map_zero,add_zero,
      ← flat_force _ _ _ ha hr h.vacuum.vanish h.vacuum.rho h.vacuum.potential
        h.vacuum.energy hg] at ht
    have he := (pair_jet h.physical_jet (MatJet.const A)).base.average
    simp only [pair_zero,add_zero] at he
    have ht' : HasDerivAt (fun r => avg (pair (u.W (γ r)).P A))
        (avg (pair F A)) (t+0) := by simpa only [add_zero] using ht
    have ht'' := ht'.comp (h := fun y => t+y) 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
    rw [mul_one] at ht''
    exact he.unique ht''
  let D := physicalRate b (γ t) - F
  have hs : Sym (physicalRate b (γ t)) := sym_jet (fun _ => (u.W _).sym) h.physical_jet
  have hs' : Sym F := piRate_sym _ _ _ _
  have hD : Sym D := fun i j => congrArg₂ (· - ·) (hs i j) (hs' i j)
  have h0 : avg (pair D D) = 0 := by
    change avg (pair (physicalRate b (γ t) - F) D) = 0
    rw [sub_pair,map_sub,he D hD,sub_self]
  have hv : packT D = 0 := by
    by_contra hne
    exact (LatticeTT.fields_positive hne).ne' ((field_pair D D).trans h0)
  exact sub_eq_zero.mp (show D = 0 from congrArg (fun v => (unpack v).1) hv)

#print axioms actual_piRate

end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
