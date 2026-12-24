import C30RSeatEndsThePhysicalInverseRadialSlotOfANormalizedGaussianOrdinaryEndIsTwoKappaTimesItsOwnRadiusWithUniformQuadraticRemainderForEveryMaterialTimeAndNegativeGravityWouldMakeItTimelikeR3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- Logarithmic stationary time on the physical normalized arm. Both the
covector and its co-rotating time vector are measured in the very same
native g; neither inequality is inferred just from an opening of cones. -/
theorem a_positive_normalized_ordinary_physical_arm_itself_pays_the_strict_absolute_scaled_inverse_and_vector_prices_for_its_logarithmic_co_rotating_time_uniformly_on_all_material_times
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ:ℝ)(O:Set (ℝ×ℝ))
 (kp:0<κ)(tp:0<T)(dp:0<δ)(oo:IsOpen O)(b:ℝ×ℝ)(hb:b∈O)
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O):
 let K:=actualSingleNullCollarRead
 let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
 let τ:=fun z:SpaceTimeModel=>axisRead 0 z-(2*κ)⁻¹*Real.log (axisRead 1 z)
 ∃a>0,Metric.closedBall b a⊆O ∧ ∃w>0,w≤δ ∧ ∃C≥0,
  ∀z:SpaceTimeModel,(K z).1∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b a→
   let r:=axisRead 1 z
   let s:=2*r/κ
   let β:=frameTwoEval (g z)⁻¹ (chartPartial τ z) (chartPartial τ z)
   |g z 0 0/s+κ^2|≤C*r ∧ |s*β+1/κ^2|≤C*r:=by
 intro K g τ
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
 obtain ⟨a,ap,ao,η,ep,ed,B,Bp,inv⟩:=the_true_inverse_radial_metric_slot_on_the_whole_time_source_has_its_uniform_quadratic_remainder_and_strictly_negative_sign_in_negative_surface_gravity H X κ T σ δ O tp dp oo b hb field
 obtain ⟨w,wp,a',aq,_,prices,_⟩:=the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times δ T dp tp O oo b hb
 obtain ⟨_,norm,_,_,_⟩:=field
 obtain ⟨ellC,_,_,repr,screen,period⟩:=norm
 obtain ⟨E,eb⟩:=prices ell ellC.continuousOn (fun z hz=>(period z hz).1)
 let C:=max (κ*|E|/2) (B/(2*κ^3))
 refine ⟨min a a',lt_min ap aq,(Metric.closedBall_subset_closedBall (min_le_left _ _)).trans ao,min η w,lt_min ep wp,(min_le_left _ _).trans ed,C,(div_nonneg (mul_nonneg kp.le (abs_nonneg E)) (by norm_num)).trans (le_max_left _ _),?_⟩
 intro z hr hz r σr β
 have rp:0<r:=hr.1
 have ra:(K z).1<η:=hr.2.trans_le (min_le_left _ _)
 have rw':(K z).1<w:=hr.2.trans_le (min_le_right _ _)
 have ya:(K z).2.2∈Metric.ball b a:=Metric.ball_subset_ball (min_le_left _ _) hz
 have yw:(K z).2.2∈Metric.ball b a':=Metric.ball_subset_ball (min_le_right _ _) hz
 have wz:z∈W:=⟨⟨(neg_lt_zero.mpr dp).trans rp,ra.trans_le ed⟩,mem_univ _,ao (Metric.ball_subset_closedBall ya)⟩
 have price:= (inv z ⟨rp,ra⟩ ya).1
 have el:|ell z|≤|E|:=(eb z ⟨⟨(neg_lt_zero.mpr wp).trans rp,rw'⟩,mem_univ _,yw⟩).trans (le_abs_self _)
 let A:=r*(-2*κ+r*ell z);let U:=r*h₂ z;let V:=r*h₃ z
 have mat:g z=gncMetricMat A U V (p z) (q z) (s z):=(repr wz).symm
 have invMat:(g z)⁻¹=gncInvMat A U V (p z) (q z) (s z):=by rw [mat];exact gnc_true_matrix_inverse _ _ _ _ _ _ (screen z wz).2.ne'
 have g00:g z 0 0=A:=by rw [mat];rfl
 have q00:((g z)⁻¹) 0 0=0:=by rw [invMat];rfl
 have q01:((g z)⁻¹) 0 1=1:=by rw [invMat];rfl
 have q10:((g z)⁻¹) 1 0=1:=by rw [invMat];rfl
 let l:=fun x:SpaceTimeModel=>Real.log (axisRead 1 x)
 have dlog:HasDerivAt Real.log (axisRead 1 z)⁻¹ (axisRead 1 z):=Real.hasDerivAt_log (show axisRead 1 z ≠ 0 from rp.ne')
 have dl:HasFDerivAt (Real.log∘(axisRead (1:Ix4):SpaceTimeModel→ℝ)) ((axisRead 1 z)⁻¹ • axisRead 1) z:=dlog.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
 have dt:HasFDerivAt τ (axisRead 0 - (2*κ)⁻¹ • (r⁻¹ • axisRead 1)) z:=
   (axisRead 0).hasFDerivAt.sub (dl.const_smul ((2*κ)⁻¹))
 let L:= -((2*κ)⁻¹*r⁻¹)
 have dτ:chartPartial τ z=(![1,L,0,0]:Ix4→ℝ):=by
   funext i;unfold chartPartial;rw [dt.fderiv];fin_cases i <;> simp [L,axisRead,eAxis]
 have βr:β=L+L+L^2*((g z)⁻¹) 1 1:=by
   dsimp only [β];rw [dτ];simp [frameTwoEval,Matrix.mulVec,dotProduct,Fin.sum_univ_four,q00,q01,q10];ring
 have vread:g z 0 0/σr+κ^2=κ*ell z/2*r:=by rw [g00];dsimp [A,σr];field_simp [rp.ne',kp.ne'] <;> ring
 have dread:σr*β+1/κ^2=(((g z)⁻¹) 1 1-2*κ*r)/(2*κ^3*r):=by rw [βr];dsimp [σr,L];field_simp [rp.ne',kp.ne'] <;> ring
 constructor
 · rw [vread,abs_mul,abs_div,abs_mul,abs_of_pos kp,abs_of_pos rp,abs_of_pos (by norm_num:0<(2:ℝ))]
   exact mul_le_mul_of_nonneg_right (((div_le_div_iff_of_pos_right (by norm_num:0<(2:ℝ))).mpr (mul_le_mul_of_nonneg_left el kp.le)).trans (le_max_left _ _)) rp.le
 · rw [dread,abs_div,abs_of_pos (by positivity:0<2*κ^3*r)]
   calc
    _ ≤ (B*r^2)/(2*κ^3*r):=div_le_div_of_nonneg_right price (by positivity)
    _ = (B/(2*κ^3))*r:=by field_simp [kp.ne',rp.ne'] <;> ring
    _ ≤ C*r:=mul_le_mul_of_nonneg_right (le_max_right _ _) rp.le
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_positive_normalized_ordinary_physical_arm_itself_pays_the_strict_absolute_scaled_inverse_and_vector_prices_for_its_logarithmic_co_rotating_time_uniformly_on_all_material_times
