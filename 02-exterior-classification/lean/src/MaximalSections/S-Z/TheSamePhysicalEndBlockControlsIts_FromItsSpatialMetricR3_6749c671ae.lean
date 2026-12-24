import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_BALANCED_PHYSICAL_END_FRAME_AND_TWO_READERS_REBASE_INTO_THE_ORIGINAL_SCALED_MATCHING_CHART_WITH_A_UNIFORM_MODEL_CONDITION_NUMBER_INDEPENDENT_OF_RADIUS_AND_STATIONARY_TIME_R3

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- In a physical end frame a positive spatial block bounds the full norm
of every actual causal column by its signed time component. In particular
one does not need to assume the time vector itself is timelike. -/
private theorem old_end_future_column_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (ell0 B : ℝ) (ell0p : 0<ell0) (B0 : 0≤B)
    (bound : ‖g‖≤B) (spatial : ∀ y : E,ell0*‖y‖^2≤g (0,y) (0,y))
    (v : ℝ×E) (future : 0<v.1) (causal : g v v≤0) :
    ‖v‖≤(1+3*B/ell0)*v.1 := by
  let x : ℝ×E := (v.1,0)
  let y : ℝ×E := (0,v.2)
  have sum : v=x+y := by
    apply Prod.ext
    · change v.1=v.1+0
      rw [add_zero]
    · change v.2=0+v.2
      rw [zero_add]
  have pair (a b : ℝ×E) : |g a b|≤B*‖a‖*‖b‖ := by
    rw [←Real.norm_eq_abs]
    refine ((g a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (g.le_opNorm a).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  have nx : ‖x‖=v.1 := by
    change ‖(v.1,(0:E))‖=v.1
    rw [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_pos future,max_eq_left future.le]
  have ny : ‖y‖=‖v.2‖ := by
    change ‖((0:ℝ),v.2)‖=‖v.2‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  have bx : -(B*v.1^2)≤g x x := by
    have h := (neg_le_of_abs_le (pair x x))
    rw [nx] at h
    nlinarith only [h]
  have by₁ : -(B*v.1*‖v.2‖)≤g x y := by
    simpa only [nx,ny] using neg_le_of_abs_le (pair x y)
  have by₂ : -(B*v.1*‖v.2‖)≤g y x := by
    have h := neg_le_of_abs_le (pair y x)
    rw [ny,nx] at h
    nlinarith only [h]
  have c := causal
  rw [sum] at c
  simp only [map_add,ContinuousLinearMap.add_apply] at c
  have p : ell0*‖v.2‖^2≤B*v.1^2+2*B*v.1*‖v.2‖ := by
    have E := spatial v.2
    change ell0*‖v.2‖^2≤g y y at E
    linarith only [E,c,bx,by₁,by₂]
  let D := 1+3*B/ell0
  have d1 : 1≤D := le_add_of_nonneg_right (div_nonneg (by positivity) ell0p.le)
  have time_le : v.1≤D*v.1 := by
    exact (one_mul v.1).symm.le.trans (mul_le_mul_of_nonneg_right d1 future.le)
  have space_le : ‖v.2‖≤D*v.1 := by
    by_contra! bad
    have vlt : v.1<‖v.2‖ := time_le.trans_lt bad
    have nz : 0<‖v.2‖ := future.trans vlt
    have m₀ : 0≤B*v.1 := mul_nonneg B0 future.le
    have b : B*v.1^2≤B*v.1*‖v.2‖ := by
      rw [pow_two,←mul_assoc]
      exact mul_le_mul_of_nonneg_left vlt.le m₀
    have b' : 3*B*v.1≤ell0*(D*v.1) := by
      have eq : ell0*D=ell0+3*B := by dsimp only [D]; field_simp [ell0p.ne'] <;> ring
      rw [←mul_assoc,eq,add_mul]
      linarith only [mul_nonneg ell0p.le future.le]
    have con : 3*B*v.1<ell0*‖v.2‖ := b'.trans_lt (mul_lt_mul_of_pos_left bad ell0p)
    have final := mul_lt_mul_of_pos_right con nz
    nlinarith only [p,b,final]
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos future]
  exact max_le time_le space_le

private theorem old_end_time_covector_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (A : 0<a) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ E‖=a := by
  let T := a • ContinuousLinearMap.fst ℝ ℝ E
  have Ta (z : ℝ×E) : T z=a*z.1 := rfl
  have upper : ‖T‖≤a := by
    apply T.opNorm_le_bound A.le
    intro z
    rw [Ta,Real.norm_eq_abs,abs_mul,abs_of_pos A,Prod.norm_def,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) A.le
  have low : a≤‖T‖ := by
    have h := T.le_opNorm ((1:ℝ),(0:E))
    rw [Ta,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,mul_one,
      Real.norm_eq_abs,abs_of_pos A,mul_one] at h
    exact h
  exact le_antisymm upper low

/-- The original physical end writer and its native local inverse turn a
uniform positive spatial block, bounded full tensor and signed normalized
time column into the *relative* clock aperture used for exact time matching.
Here the physical comparison is on the old, unchanged g and its actual
closed future cone, not a temporal covector of a substituted model. -/
theorem c30rTod5_the_actual_normalized_physical_end_frame_and_its_spatial_lower_bound_pay_the_clock_and_log_radius_prices
    {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
    [IsManifold CutModel ∞ S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ClassificationInput (M:=M) (S:=S)) (I : SpaceTimeModel≃L[ℝ](ℝ×E))
    (F : ℝ×E→M) (Fs : MDifferentiableAt 𝓘(ℝ,ℝ×E) STModel F 0)
    (t ell : M→ℝ) (ts : MDifferentiableAt STModel RModel t (F 0))
    (ls : MDifferentiableAt STModel RModel ell (F 0)) (a ell0 B C : ℝ)
    (ap : 0<a) (ell0p : 0<ell0) (B0 : 0≤B) (Cp : 0<C)
    (g : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (gB : ‖g‖≤B)
    (spatial : ∀ y : E,ell0*‖y‖^2≤g (0,y) (0,y))
    (timeRead : fderiv ℝ (t∘F) 0=a • ContinuousLinearMap.fst ℝ ℝ E)
    (logged : ‖fderiv ℝ (ell∘F) 0‖≤C*a) :
    let D := mfderiv 𝓘(ℝ,ℝ×E) STModel F 0
    Function.Bijective D →
    (∀ u v,g u v=H.g (F 0) (D u) (D v)) →
    (∀ v,FutureCausal H.g H.timeDirection (F 0) (D v)→0<v.1) →
    ∃ (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel),
      let κ := (1+3*B/ell0)⁻¹/((1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖))
      let R := C*((1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖))
      let T := fderiv ℝ (actualGraphWriteOwnEndClock (F 0) L t) 0
      let b := fderiv ℝ (actualGraphWriteOwnEndClock (F 0) L ell) 0
      0<κ ∧ 0<R ∧ Metric.ball T (κ*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (F 0) L
        ∧ ‖b‖≤R*‖T‖ := by
  intro D DI read future
  let T := a • ContinuousLinearMap.fst ℝ ℝ E
  let K := 1+3*B/ell0
  have Kp : 0<K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) ell0p.le)
  have nT : ‖T‖=a := old_end_time_covector_norm a ap
  have cone :
      Metric.ball (fderiv ℝ (t∘F) 0) (K⁻¹*‖fderiv ℝ (t∘F) 0‖)⊆
      {b : (ℝ×E)→L[ℝ]ℝ|∀ v,FutureCausal H.g H.timeDirection (F 0) (D v)→0<b v} := by
    rw [timeRead]
    intro b near v V
    change ℝ×E at v
    have near' : b∈Metric.ball T (K⁻¹*‖T‖) := near
    rw [Metric.mem_ball,dist_eq_norm,nT] at near'
    have n : ‖b-T‖<K⁻¹*a := near'
    have vr : 0<v.1 := future v V
    have vv : g v v≤0 := (read v v).trans_le V.1
    have p := old_end_future_column_bound g ell0 B ell0p B0 gB spatial v vr vv
    have nz : 0<‖v‖ := by
      rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos vr]
      exact vr.trans_le (le_max_left _ _)
    have bnd : |(b-T) v|≤‖b-T‖*‖v‖ := by rw [←Real.norm_eq_abs]; exact (b-T).le_opNorm v
    have h : |(b-T) v|<a*v.1 := by
      calc
        _≤‖b-T‖*‖v‖ := bnd
        _< (K⁻¹*a)*‖v‖ := mul_lt_mul_of_pos_right n nz
        _≤ (K⁻¹*a)*(K*v.1) := mul_le_mul_of_nonneg_left p (mul_nonneg (inv_nonneg.mpr Kp.le) ap.le)
        _=a*v.1 := by field_simp [Kp.ne']
    have hv := (abs_lt.mp h).1
    change -(a*v.1)< b v-a*v.1 at hv
    linarith only [hv]
  have ratio : ‖fderiv ℝ (ell∘F) 0‖≤C*‖fderiv ℝ (t∘F) 0‖ := by
    rw [timeRead,nT]
    exact logged
  obtain ⟨L,_,_,_,A,C',circ,rel⟩ :=
    H.the_physical_balanced_end_frame_generates_its_own_scaled_native_chart_and_the_uniform_dual_clock_aperture_and_radial_ratio_used_in_the_actual_global_time_matching
      I F Fs t ell ts ls K⁻¹ C (inv_pos.mpr Kp) Cp DI cone ratio
  exact ⟨L,A,C',circ,rel⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_normalized_physical_end_frame_and_its_spatial_lower_bound_pay_the_clock_and_log_radius_prices