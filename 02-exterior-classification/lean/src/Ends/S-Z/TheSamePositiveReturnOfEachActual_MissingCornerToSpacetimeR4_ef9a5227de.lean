import C30RSeatEndsTheGenuineOpenPositiveQuadrantOfOneFinitePhysicalFaceSufficesForASmoothAmbientReflectionEvenWhenTheCornerIsOnlyTheLimitOfItsTrueHorizonReceiversR4
import C30RSeatEndsTheActualOrVirtualAngularZeroSectionOfEveryPositiveReturnRindlerPatchIsTotallyGeodesicForItsOwnSignedMetricAndItsTrueExteriorTimeDirectionIsStrictlyTimelikeR3
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2


private theorem zeroNormalSlots(z:E)(hz:actualGraphNormalRadius z=0):z 0=0 ∧ z 1=0:=by
 have jp:=actualFaceReflectLinear_fixes_axis z hz
 have each(n:Ix4)(rn:actualGraphFaceMetricSign n=(-1:ℝ)):z n=0:=by
   have hn:=congrArg (fun x:E=>x n) jp
   change actualFaceReflectLinear z n=z n at hn
   rw [actualFaceReflectLinear_slot,rn] at hn;linarith
 exact ⟨each 0 rfl,each 1 rfl⟩

private theorem cornerAmbientAxisIsReal (i:Ix4):actualFaceAmbientAxis i=eAxis i:=by
 apply PiLp.ext;intro j
 rw [actualFaceAmbientAxis_read]
 by_cases h:j=i
 · subst j;simp [eAxis]
 · simp [eAxis,h,Ne.symm h]

/-- The signed coordinates may be a virtual completion. The original metric
is read only at positive exterior points, where it is the actual pullback. -/
theorem the_same_physical_finite_horizon_return_materializes_a_symmetric_normal_reflection_extending_its_literal_original_metric_in_every_real_or_missing_angular_corner
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let B:=actualFaceNullBlendedMetric A.g
 ∃r>0,closedBall x r⊆A.O ∧ (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) (ball x r))
 ∧ actualGraphFaceMetricPull B=B
 ∧ (∀z∈closedBall x r,0≤z 0→0≤z 1→B z=A.g z)
 ∧ (∀z∈ball x r,0<z 0→0<z 1→A.X z∈H.outside ∧
      A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)) ∧ B z=restMassActualNativeSpacetimeTensorPull A.X H.g z)
 ∧ (B x).det<0:=by
 classical
 intro x B
 have z0:x 0=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have z1:x 1=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have xo:x∈A.O:=A.in_chart (A.foot i A.center)
 let O:Opens E:=⟨(A.O:Set E) ∩ {z:E|z 0<d ∧ z 1<d},A.O.isOpen.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have ox:x∈O:=⟨xo,z0.symm ▸ dp,z1.symm ▸ dp⟩
 have eqn(z:E)(hz:z∈O)(ha:0<z 0)(hb:0<z 1):A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)):=(A.positive_room z hz.1 ha hb).2.2.1
 have move(z:E)(hz:z∈O)(hB:gncActualFourQuadrantBoostCL a z∈O)(ha:0<z 0)(hb:0<z 1):
   A.X (gncActualFourQuadrantBoostCL a z)=H.flow.eval T (A.X z):=by
   let F:=gncActualFourQuadrantBoostCL a
   have val:F z 0=a*z 0 ∧ F z 1=z 1/a ∧ F z 2=z 2 ∧ F z 3=z 3:=by
     rw [show F z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
     exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
   obtain ⟨v0,v1,v2,v3⟩:=val
   have ap:=zero_lt_one.trans gt
   have h₀:0<F z 0:=v0.symm ▸ mul_pos ap ha
   have h₁:0<F z 1:=v1.symm ▸ div_pos hb ap
   have p:(z 0,z 1)∈truePositiveNormalSquare d:=⟨⟨ha,hz.2.1⟩,hb,hz.2.2⟩
   have pp:(a*z 0,z 1/a)∈truePositiveNormalSquare d:=⟨⟨mul_pos ap ha,v0 ▸ hB.2.1⟩,div_pos hb ap,v1 ▸ hB.2.2⟩
   rw [eqn z hz ha hb,eqn _ hB h₀ h₁]; change G ((F z 0,F z 1),A.θ.symm (F z 2,F z 3))=_
   rw [v0,v1,v2,v3];exact (ret _ p pp _).symm


 have SM(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>A.g z k l) O:=(A.smooth k l).1.mono (show (O:Set E)⊆A.O from inter_subset_left)
 have both:=both_actual_tensors_have_their_one_sided_boost_weight_on_each_genuine_positive_point_near_a_closed_angular_mark H A.X T a gt O A.g A.f
   (fun k l=>⟨SM k l,(A.smooth k l).2.mono (show (O:Set E)⊆A.O from inter_subset_left)⟩)
   (fun z h za zb=>by obtain ⟨rk,_,_,gr,ef⟩:=A.positive_room z h.1 za zb;exact ⟨rk,gr,ef⟩) move
 have ah(k:Ix4):gncActualFourQuadrantBoostCL a (actualFaceAmbientAxis k)=actualFaceBoostScalar a k • actualFaceAmbientAxis k:=by
   rw [cornerAmbientAxisIsReal,scaleColumns]
 have fixed(z:E)(_hz:z∈O)(h0:actualGraphNormalRadius z=0):gncActualFourQuadrantBoostCL a z=z:=by
   obtain ⟨p,q⟩:=zeroNormalSlots z h0
   exact (gnc_actual_four_quadrant_boost_is_same_linear_map a z).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a z p q)
 have xa:actualGraphNormalRadius x=0:=by simp [actualGraphNormalRadius,z0,z1]
 obtain ⟨r,rp,inside,sm,inv,same⟩:=
    every_true_signed_four_tensor_with_its_actual_discrete_return_only_on_the_original_open_positive_wedge_has_a_smooth_exactly_reflection_invariant_extension_agreeing_on_the_entire_closed_physical_quadrant
      A.g O x a ox xa gt (gncActualFourQuadrantBoostCL a) ah fixed SM (by
        intro y hy az k l
        have out:=both {y} (singleton_subset_iff.mpr hy)
           (fun q hq=>by have qy:q=y:=mem_singleton_iff.mp hq;rw [qy];exact zeroNormalSlots y az) y (mem_singleton _) k l
        exact out.mono (fun z h x0 x1=>(h x0 x1).1))
 refine ⟨r,rp,fun z hz=>(inside hz).1,sm,inv,same,?_,?_⟩
 · intro z hz z0 z1
   have u:=A.positive_room z (inside (ball_subset_closedBall hz)).1 z0 z1
   exact ⟨u.2.1,u.2.2.1,(same z (ball_subset_closedBall hz) z0.le z1.le).trans u.2.2.2.1⟩
 · change (actualFaceNullBlendedMetric A.g x).det<0
   rw [same x (mem_closedBall_self rp.le) z0.ge z1.ge];exact A.det x xo
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_finite_horizon_return_materializes_a_symmetric_normal_reflection_extending_its_literal_original_metric_in_every_real_or_missing_angular_corner
