import ScalarWardDisjoint

/-!
# Sharpness at four slots

Every disjoint matrix test with at most six outside letters and unequal
bra and ket lengths holds. The equally split (3,3) test fails. The
commutator has finite, local, nonzero second moments on two excitations.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000
set_option maxRecDepth 4300


theorem irregular_right {k l : ℕ} (hk : k+l ≤ 6) (hl : l ≤ 2) : WeakAt A k l := by
  intro f g hfg v w hv hw
  let j := k - 4
  have hh : (v.drop j).length ≤ 4 := by rw [List.length_drop]; unfold j; omega
  have hz : (v.take j).reverse.length + w.length ≤ 2 := by
    rw [List.length_reverse,List.length_take]
    unfold j
    omega
  obtain ⟨u,hu⟩ := word_limit (v.drop j) hh
  have p := hu.limit.inner (𝕜:=ℝ) (off_law (mul_zero_of_disjoint hfg) _ _ hz).limit
  simp_rw [← shift_bra,List.take_append_drop,inner_zero_right] at p
  exact p

theorem disjoint_except {k l : ℕ} (hk : k+l ≤ 6) (he : k ≠ 3 ∨ l ≠ 3) :
    WeakAt A k l := by
  by_cases hl : l ≤ 2
  · exact irregular_right hk hl
  intro f g hfg v w hv hw
  have p := irregular_right (k:=l) (l:=k) (by omega) (by omega) f g hfg w v hw hv
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa only [neg_zero] using p.neg).congr'
  filter_upwards with n
  rw [Stage.skew _ _ _ ((A n).word v),real_inner_comm]

theorem not_center : ¬ WeakAt A 3 3 := by
  intro h
  obtain ⟨f,g,k,l,r,hr,hlim⟩ := response
  have h₀ := Depth.bracket_word (k:=2) (wordCap (by decide)) smeared
    (fun u => weak (by decide) (u • axis 0)) h f g [k,l] rfl
  change Tendsto (fun n => ‖(A n).bracket f g ((A n).word [k,l])‖) atTop (𝓝 0) at h₀
  exact hr.ne (tendsto_nhds_unique h₀ hlim)

theorem finite : FiniteMoments A 2 := by
  intro f g w hw
  obtain ⟨h,l,rfl⟩ := List.length_eq_two.mp hw
  exact ⟨_,by simpa only [Stage.moment_sq] using (comm_limit f g h l).limit.norm.pow 2⟩

theorem local_moments : OffMoments A 2 := by
  intro f g h w hw
  have he := (off_law (mul_zero_of_disjoint h.disjoint) [] w (by simp [hw])).limit
  change Tendsto (fun n => (A n).bracket f g ((A n).word w)) atTop (𝓝 0) at he
  simpa only [Stage.moment_sq,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))] using he.norm.pow 2

theorem survives :
    ∃ f g h l : R, ∃ r : ℝ, 0 < r ∧
      Tendsto (fun n => (A n).moment f g ((A n).word [h,l])) atTop (𝓝 r) := by
  obtain ⟨f,g,h,l,r,hr,he⟩ := response
  exact ⟨f,g,h,l,r^2,by positivity,by simpa only [Stage.moment_sq] using he.pow 2⟩

theorem unbounded_fifth :
    ∃ f g h l : R, Tendsto (fun n => ‖(A n).word [f,f,g,h,l]‖) atTop atTop := by
  let k := cs 0*cs 1*cs 2
  have he := (last_limit (sn 0) (sn 1) (sn 2) k).limit.norm
  rw [top_norm,abs_of_pos positive] at he
  exact ⟨_,_,_,_,fourth_cost (weak (by decide)) _ _ _ _ (half_pos positive)
    (he.eventually (le_mem_nhds (half_lt_self positive)))⟩

def answer (f g h l : R) :=
  JetWard.Regulated.comm (normal A f) (normal A g) * (normal A h * normal A l)

def change (X : Drift) (f g h l : R) :=
  answer (act X f) g h l + answer f (act X g) h l +
    (answer f g (act X h) l + answer f g h (act X l))

theorem answer_ward (X : Drift) (f g h l : R) :
    Tendsto (fun n => ⟪state A (change X f g h l) n,state A (answer f g h l) n⟫_ℝ)
      atTop (𝓝 0) := by
  obtain ⟨_,hm⟩ := weak (j:=4) (by decide) X
  have e := ((hm.letter f).commutator (hm.letter g) (by decide)).mul
    ((hm.letter h).mul (hm.letter l) (by decide)) (by decide)
  rw [add_mul,mul_add] at e
  exact hm.diag e

#print axioms disjoint_except
#print axioms not_center
#print axioms finite
#print axioms local_moments
#print axioms survives
#print axioms unbounded_fifth
#print axioms answer_ward
end ADM.Quantum.ScalarWard.Four
