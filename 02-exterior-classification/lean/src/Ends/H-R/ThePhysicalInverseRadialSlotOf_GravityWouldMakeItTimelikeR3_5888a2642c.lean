import C30RSeatEndsTheSameSignedMaterialGaussianRoomPaysItsOwnCompactFundamentalSlabAndFullNoncompactTimeScaledWordEstimatesOnAnActualSmallerAngularDiskWithoutAnyAssumedDomainOrBoundR2
import C30RSeatEndsTheActualNormalizedPeriodicOrdinaryGeneratorIncludingTheZeroKappaCasePaysTheFullEinsteinMaxwellRadialRecurrenceAndAllItsTrueMetricAndFaradayJetsAtEveryAngle
import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


theorem the_true_inverse_radial_metric_slot_on_the_whole_time_source_has_its_uniform_quadratic_remainder_and_strictly_negative_sign_in_negative_surface_gravity
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ:ℝ)(O:Set (ℝ×ℝ))
    (tp:0<T)(dp:0<δ)(oo:IsOpen O)(b:ℝ×ℝ)(hb:b∈O)
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O):
    let K:=actualSingleNullCollarRead;let Y:=X∘K
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g
    ∃a>0,Metric.closedBall b a⊆O ∧ ∃η>0,η≤δ ∧ ∃B≥0,
      ∀z:SpaceTimeModel,(K z).1∈Ioo (0:ℝ) η→(K z).2.2∈Metric.ball b a→
        let r:=axisRead 1 z
        |((g z)⁻¹) 1 1-2*κ*r|≤B*r^2 ∧ (κ<0→((g z)⁻¹) 1 1<0):=by
  intro K Y g
  let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
  let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
  let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  let A:=fun z=>gncActualRadialQuadratic (ell z) (h₂ z) (h₃ z) (p z) (q z) (s z)
  obtain ⟨pde,norm,_,_,_⟩:=field
  obtain ⟨wo,_,_,_,gs,_,_,_,_,per⟩:=pde
  obtain ⟨ec,c₂,c₃,repr,screen,eq⟩:=norm
  have E:ContinuousOn ell W:=ec.continuousOn
  have H₂:ContinuousOn h₂ W:=c₂.continuousOn
  have H₃:ContinuousOn h₃ W:=c₃.continuousOn
  have Pc:ContinuousOn p W:=(gs 2 2).continuousOn
  have Qc:ContinuousOn q W:=(gs 2 3).continuousOn
  have Sc:ContinuousOn s W:=(gs 3 3).continuousOn
  have den:ContinuousOn (fun z=>gncScreenDet (p z) (q z) (s z)) W:=(Pc.mul Sc).sub (Qc.pow 2)
  have nz:∀z∈W,gncScreenDet (p z) (q z) (s z)≠0:=fun z hz=>(screen z hz).2.ne'
  have ac:ContinuousOn A W:=((E.neg).sub (H₂.mul (((Qc.mul H₃).sub (Sc.mul H₂)).div den nz))).sub (H₃.mul (((Qc.mul H₂).sub (Pc.mul H₃)).div den nz))
  have AP:∀z∈W,A (z+T • eAxis 0)=A z:=by
    intro z hz
    have base:g (z+T • eAxis 0)=g z:=(per z hz).1
    have e:ell (z+T • eAxis 0)=ell z ∧ h₂ (z+T • eAxis 0)=h₂ z ∧ h₃ (z+T • eAxis 0)=h₃ z:=eq z hz
    simp only [A,p,q,s,base,e.1,e.2.1,e.2.2]
  obtain ⟨c,cp,a,ap,ao,all,_⟩:=the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times δ T dp tp O oo b hb
  obtain ⟨B,price⟩:=all A ac AP
  let B':=|B|+1
  have bp:0<B':=by dsimp [B'];linarith only [abs_nonneg B]
  let eps:=if κ<0 then -κ/B' else 1
  have epsPos:0<eps:=by dsimp [eps];split_ifs with hk;exact div_pos (neg_pos.mpr hk) bp;norm_num
  let η:=min δ (min c eps)
  have ηp:0<η:=lt_min dp (lt_min cp epsPos)
  have de:η≤δ:=min_le_left _ _
  have ce:η≤c:=(min_le_right δ _).trans (min_le_left _ _)
  have ee:η≤eps:=(min_le_right δ _).trans (min_le_right _ _)
  refine ⟨a,ap,ao,η,ηp,de,B',bp.le,?_⟩
  intro z zr za r
  have rp:0<r:=zr.1
  have wz:z∈W:=⟨⟨(neg_lt_zero.mpr dp).trans zr.1,zr.2.trans_le de⟩,mem_univ _,ao (Metric.ball_subset_closedBall za)⟩
  have hB:|A z|≤B:=price z ⟨⟨(neg_lt_zero.mpr cp).trans zr.1,zr.2.trans_le ce⟩,mem_univ _,za⟩
  have bB:B≤B':=by dsimp [B'];linarith only [le_abs_self B]
  have inv:=gnc_actual_inverse_radial_factors κ ell h₂ h₃ p q s z (nz z wz)
  have invRead:=inv.1
  rw [show gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*ell z) h₂ h₃ p q s z=g z from repr wz] at invRead
  change ((g z)⁻¹) 1 1=2*κ*r+r^2*A z at invRead
  refine ⟨?_,?_⟩
  · rw [invRead,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm B']
    exact mul_le_mul_of_nonneg_left (hB.trans bB) (sq_nonneg _)
  · intro hk
    have e:eps= -κ/B':=if_pos hk
    have ru:r<η:=zr.2
    have low:r< -κ/B':=by
      have smaller:r<eps:=ru.trans_le ee
      rw [e] at smaller
      exact smaller
    have lt:r*B'< -κ:=(lt_div_iff₀ bp).mp low
    have sa:r*A z< -κ:=(mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB.trans bB)) rp.le).trans_lt lt
    have bad:2*κ+r*A z<0:=by linarith
    rw [invRead,show 2*κ*r+r^2*A z=r*(2*κ+r*A z) by ring]
    exact mul_neg_of_pos_of_neg rp bad
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_inverse_radial_metric_slot_on_the_whole_time_source_has_its_uniform_quadratic_remainder_and_strictly_negative_sign_in_negative_surface_gravity
