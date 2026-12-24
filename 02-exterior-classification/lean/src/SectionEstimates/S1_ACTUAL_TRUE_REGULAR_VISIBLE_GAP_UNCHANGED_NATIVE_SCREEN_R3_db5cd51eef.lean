import TOD4_TOD5_S1_ACTUAL_THE_INWARD_SAMPLE_STAYS_IN_THE_OPEN_REAL_HALF_SCREEN_ON_A_WHOLE_CLOCK_CHART_GERM_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SIGNED_VISIBLE_GAP_FLATTENS_ITS_OWN_SCREEN_BY_AN_IDENTITY_JET_CHART_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

private theorem actualS1_regularGap_nativeStep
    (h : SpaceModel→ℝ) (p d : SpaceModel) (R C : ℝ) (C₀ : 0<C)
    (D : ∀ z∈ball p R,DifferentiableAt ℝ h z∧
      ‖fderiv ℝ h z‖≤C∧3*C≤fderiv ℝ h z d)
    (x y : SpaceModel) (ε : ℝ) (ε₀ : 0<ε) (Y : ‖y‖≤2*ε)
    (X : 0≤h x) (room : dist x p+ε*(‖d‖+2)<R) :
    x+ε•d-y∈ball p R∧0<h (x+ε•d-y) := by
  let v := ε•d-y
  let γ : ℝ→SpaceModel := fun t=>x+t•v
  have vb : ‖v‖≤ε*(‖d‖+2) := by
    dsimp only [v]
    calc
      ‖ε•d-y‖≤‖ε•d‖+‖y‖ := norm_sub_le _ _
      _≤ε*‖d‖+2*ε := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ε₀]; gcongr
      _=ε*(‖d‖+2) := by ring
  have inside (t : ℝ) (T : t∈Icc (0:ℝ) 1) : γ t∈ball p R := by
    have E : dist (γ t) x= t*‖v‖ := by
      rw [dist_eq_norm,show γ t-x=t•v by simp [γ],norm_smul,Real.norm_eq_abs,abs_of_nonneg T.1]
    have le : t*‖v‖≤‖v‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right T.2 (norm_nonneg v)
    have k : dist (γ t) x≤ε*(‖d‖+2) := E.le.trans (le.trans vb)
    have m : ε*(‖d‖+2)+dist x p<R := by linarith only [room]
    exact mem_ball.mpr ((dist_triangle (γ t) x p).trans_lt
      ((add_le_add k (le_refl (dist x p))).trans_lt m))
  let f := h∘γ
  have γC : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hC : ContinuousOn h (ball p R) := fun z Z=>(D z Z).1.continuousAt.continuousWithinAt
  have fC : ContinuousOn f (Icc (0:ℝ) 1) := hC.comp γC.continuousOn inside
  have FM : StrictMonoOn f (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) fC
    intro t T
    have tb : γ t∈ball p R := inside t (interior_subset T)
    obtain ⟨hd,bound,low⟩ := D (γ t) tb
    have γd : HasDerivAt γ v t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const v).const_add x)
    rw [(hd.hasFDerivAt.comp_hasDerivAt t γd).deriv]
    let P := fderiv ℝ h (γ t)
    have Yn : P y≤C*(2*ε) := calc
      _≤‖P y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _≤‖P‖*‖y‖ := P.le_opNorm y
      _≤C*(2*ε) := mul_le_mul bound Y (norm_nonneg y) C₀.le
    change 0<P (ε•d-y)
    rw [map_sub,map_smul,smul_eq_mul]
    have V := mul_le_mul_of_nonneg_left low ε₀.le
    nlinarith only [Yn,V,mul_pos C₀ ε₀]
  have B : f 0<f 1 := FM ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one
  have E : γ 1=x+ε•d-y := by simp only [γ,one_smul,v]; abel
  refine ⟨E ▸ inside 1 ⟨zero_le_one,le_rfl⟩,?_⟩
  change h (γ 0)<h (γ 1) at B
  rw [show γ 0=x by simp [γ],E] at B
  exact X.trans_lt B

set_option maxHeartbeats 3500000 in
/-- The real gap need not be replaced by a different weak height
or an unrelated coordinate screen. One fixed inward direction in
the original chart pays a whole kernel ball, with an extra open
neighborhood of every test point of the closed visible patch. -/
theorem actualS1_true_regular_signed_gap_pays_a_uniform_native_inward_kernel_with_open_sampling_buffer
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpaceModel→ℝ) (p : SpaceModel)
    (pO : p∈O) (S : ContDiffAt ℝ 1 h p) (hp : 0≤h p)
    (regular : h p=0→fderiv ℝ h p≠0) :
    ∃ (d : SpaceModel) (r ε₀ : ℝ),0<r∧0<ε₀∧closedBall p r⊆O∧
      ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈closedBall p r,0≤h x→
        ∀ᶠ q in 𝓝 x,∀ y : SpaceModel,‖y‖≤ε→
          q+ε•d-y∈O∧0<h (q+ε•d-y) := by
  by_cases H : h p=0
  · let A := fderiv ℝ h p
    let C := ‖A‖+1
    have C₀ : 0<C := by dsimp [C]; positivity
    have K : ∃ w : SpaceModel,A w≠0 := by
      by_contra N
      push Not at N
      exact regular H (ContinuousLinearMap.ext fun w=>N w)
    obtain ⟨w,W⟩ := K
    let d : SpaceModel := (4*C/(A w))•w
    have J : A d=4*C := by
      change A ((4*C/(A w))•w)=4*C
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ W]
    have SC := (S.fderiv_right (m:=0) (by simp)).continuousAt
    have Q : ContinuousAt (fun z=>fderiv ℝ h z d) p :=
      ((S.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
    have ev : ∀ᶠ z in 𝓝 p,z∈O∧DifferentiableAt ℝ h z∧
        ‖fderiv ℝ h z‖≤C∧3*C≤fderiv ℝ h z d := by
      filter_upwards [Oo.eventually_mem pO,S.eventually (by decide),
        SC.norm.tendsto.eventually (Iio_mem_nhds (show ‖A‖<C by dsimp [C]; linarith)),
        Q.tendsto.eventually (Ioi_mem_nhds (show 3*C<A d by rw [J]; linarith only [C₀]))] with z Zo Z M P
      exact ⟨Zo,Z.differentiableAt (by simp),M.le,P.le⟩
    obtain ⟨R,R₀,B⟩ := Metric.mem_nhds_iff.mp ev
    let r := R/3
    let e₀ := R/(3*(‖d‖+2))
    have length : 0<‖d‖+2 := by positivity
    have r₀ : 0<r := by dsimp [r]; positivity
    have er : 0<e₀ := by dsimp [e₀]; positivity
    have Csub : closedBall p r⊆O := by
      intro z Z
      exact (B (mem_ball.mpr ((mem_closedBall.mp Z).trans_lt
        (show r<R by dsimp [r]; linarith only [R₀])))).1
    refine ⟨d,r,e₀,r₀,er,Csub,?_⟩
    intro ε E x X nonneg
    have εb : ε*(‖d‖+2)<R/3 := by
      have hb := (lt_div_iff₀ (by positivity : 0<3*(‖d‖+2))).mp E.2
      nlinarith only [hb]
    have fit : dist x p+ε*(‖d‖+2)<R := by
      have X' := mem_closedBall.mp X
      dsimp only [r] at X'
      linarith only [X',εb,R₀]
    filter_upwards [ball_mem_nhds x E.1] with q Q
    intro y Y
    have n : ‖q-x‖<ε := by rw [←dist_eq_norm]; exact mem_ball.mp Q
    have yy : ‖y-(q-x)‖≤2*ε :=
      (norm_sub_le _ _).trans (by linarith only [n,Y])
    have I := actualS1_regularGap_nativeStep h p d R C C₀
      (fun z Z=>(B Z).2) x (y-(q-x)) ε E.1 yy nonneg fit
    have e : x+ε•d-(y-(q-x))=q+ε•d-y := by abel
    rw [e] at I
    exact ⟨(B I.1).1,I.2⟩
  · have hp' : 0<h p := lt_of_le_of_ne hp (Ne.symm H)
    obtain ⟨R,R₀,B⟩ := Metric.mem_nhds_iff.mp
      ((Oo.eventually_mem pO).and (S.continuousAt.tendsto.eventually (Ioi_mem_nhds hp')))
    let r := R/3
    have r₀ : 0<r := by dsimp [r]; positivity
    refine ⟨0,r,r,r₀,r₀,?_,?_⟩
    · intro z Z
      exact (B (mem_ball.mpr ((mem_closedBall.mp Z).trans_lt (by dsimp [r]; linarith only [R₀])))).1
    · intro ε E x X _
      filter_upwards [ball_mem_nhds x E.1] with q Q
      intro y Y
      have d₁ : dist (q-y) q=‖y‖ := by
        rw [dist_eq_norm,show q-y-q= -y by abel,norm_neg]
      have d₂ := (dist_triangle (q-y) q p).trans
        (add_le_add (d₁.le.trans Y) (le_refl (dist q p)))
      have d₃ := (dist_triangle q x p).trans
        (add_le_add (mem_ball.mp Q).le (mem_closedBall.mp X))
      have E' : ε<r := E.2
      have fit : dist (q-y) p<R := by
        dsimp only [r] at d₃ E'
        linarith only [d₂,d₃,E']
      have Q' : q-y∈O∧0<h (q-y) := B (mem_ball.mpr fit)
      simpa only [smul_zero,add_zero] using Q'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_regular_signed_gap_pays_a_uniform_native_inward_kernel_with_open_sampling_buffer
