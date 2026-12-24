import C30RSeatEndsOneAndTheSameInvolutiveSignedOpenRoomReflectsAllReturnInvariantFieldsAndKeepsTheirEntireOriginalClosedQuadrantWithoutChoosingANewNeighborhoodForEachParameter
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

theorem both_literal_spacetime_fields_in_the_same_genuine_positive_material_room_admit_one_common_smooth_signed_double_normal_extension_with_the_exact_opposite_quadrant_component_signs
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let B:=actualFaceNullBlendedMetric A.g
 let E₀:=actualFaceNullBlendedMetric A.f
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆A.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U ∧ ContDiffOn ℝ ∞ (fun z=>E₀ z k l) U) ∧
 actualGraphFaceMetricPull B=B ∧ actualGraphFaceMetricPull E₀=E₀ ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=A.g z ∧ E₀ z=A.f z) ∧
 (∀z∈U,0<z 0→0<z 1→A.X z∈H.outside ∧ A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)) ∧
 B z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧ E₀ z=restMassActualNativeSpacetimeTensorPull A.X H.F z) ∧
 (∀z∈U,z 0≤0→z 1≤0→∀k l,
 B z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.g (actualFaceReflectLinear z) k l ∧
 E₀ z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.f (actualFaceReflectLinear z) k l):=by
 classical
 intro x B E₀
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
 obtain ⟨U,ux,sub,rev,field⟩:=one_fixed_open_symmetric_physical_room_about_the_true_or_virtual_corner_keeps_every_original_positive_wedge_return_field_with_all_its_own_smooth_spacetime_slots O x ox xa
 have hit(z:E)(zo:z∈O)(axis:actualGraphNormalRadius z=0)(k l:Ix4):=both {z} (singleton_subset_iff.mpr zo)
   (fun q hq=>by have qz:q=z:=mem_singleton_iff.mp hq;rw [qz];exact zeroNormalSlots z axis) z (mem_singleton _) k l
 obtain ⟨bg,ig,cg⟩:=field A.g a gt _ ah fixed SM (fun z hz zr k l=>(hit z hz zr k l).mono (fun _ f a b=>(f a b).1))
 obtain ⟨bf,iffF,cf⟩:=field A.f a gt _ ah fixed (fun k l=>(A.smooth k l).2.mono (show (O:Set E)⊆A.O from inter_subset_left)) (fun z hz zr k l=>(hit z hz zr k l).mono (fun _ f a b=>(f a b).2))
 refine ⟨U,ux,fun z hz=>(sub hz).1,rev,fun k l=>⟨bg k l,bf k l⟩,ig,iffF,fun z hz h0 h1=>⟨cg z hz h0 h1,cf z hz h0 h1⟩,?_,?_⟩
 · intro z hz z0 z1
   obtain ⟨_,ext,point,gr,fr⟩:=A.positive_room z (sub hz).1 z0 z1
   exact ⟨ext,point,(cg z hz z0.le z1.le).trans gr,(cf z hz z0.le z1.le).trans fr⟩
 · intro z hz z0 z1 k l
   have j0:0≤actualFaceReflectLinear z 0:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 0;linarith
   have j1:0≤actualFaceReflectLinear z 1:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 1;linarith
   have rt (Q F:Cov2)(inv:actualGraphFaceMetricPull Q=Q)(read:Q (actualFaceReflectLinear z)=F (actualFaceReflectLinear z)):
       Q z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*F (actualFaceReflectLinear z) k l:=by
     have pe:=congrArg (fun V:Cov2=>V z k l) inv
     change actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*Q (actualGraphSpacetimeFaceReflect z) k l=Q z k l at pe
     rw [←actualFaceReflectLinear_reads_same] at pe
     exact pe.symm.trans (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*m k l) read)
   exact ⟨rt B A.g ig (cg _ (rev hz) j0 j1),rt E₀ A.f iffF (cf _ (rev hz) j0 j1)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_literal_spacetime_fields_in_the_same_genuine_positive_material_room_admit_one_common_smooth_signed_double_normal_extension_with_the_exact_opposite_quadrant_component_signs
