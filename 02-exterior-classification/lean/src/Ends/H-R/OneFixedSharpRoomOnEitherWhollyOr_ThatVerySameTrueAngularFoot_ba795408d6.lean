import C30RSeatEndsTheActualStationaryErnstFamilyOfAnOriginalFiniteHorizonRoomHasOneCommonOpenReflectionExtensionForAllParametersBeforeTakingAnyOppositePhysicalLimit
import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Fixed angular readers and the same stationary motion are used on both kinds of two-normal ends. -/
theorem every_mark_of_the_same_already_counted_mixed_physical_room_has_a_single_actual_signed_reflection_neighborhood_for_all_original_sharp_parameters_without_a_spacetime_point_at_its_missing_corner
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
 (x:E)(xk:x∈W.K):
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (W.g s)
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=W.g s z) ∧
 ∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z:=by
 classical
 have xo:x∈W.O:=by simpa only [zero_smul,add_zero] using W.inside x xk 0 ⟨le_rfl,W.pos.le⟩
 obtain ⟨z0,z1⟩:=W.origin x xk
 let O:Opens E:=⟨(A.O:Set E)∩{z:E|z 0<d∧z 1<d},A.O.isOpen.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have ox:x∈O:=⟨W.domain xo,z0.symm ▸ dp,z1.symm ▸ dp⟩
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


 let F:=gncActualFourQuadrantBoostCL a
 let V:=W.O ⊓ (O ⊓ (⟨F ⁻¹' O,O.isOpen.preimage F.continuous⟩:Opens E))
 have fx:F x=x:=(gnc_actual_four_quadrant_boost_is_same_linear_map a x).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a x z0 z1)
 have xv:x∈V:=⟨xo,ox,show F x∈O by rw [fx];exact ox⟩
 have sq(z:E)(zv:z∈V)(p₀:0<z 0)(p₁:0<z 1):A.X (gncActualFourQuadrantBoost a z)=H.flow.eval T (A.X z):=by
   rw [←gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact move z zv.2.1 zv.2.2 p₀ p₁
 obtain ⟨U,ux,sub,rev,res⟩:=one_and_the_same_original_signed_room_reflects_every_member_of_the_actual_stationary_canonical_family_and_reads_its_unchanged_true_spacetime_tensor_on_the_entire_positive_wedge H Qe A.X T a gt V
    (fun z hz z0 z1=>let r:=A.positive_room z hz.2.1.1 z0 z1;⟨r.1.1,r.2.1⟩) sq W.g
    (fun s hs z hz=>W.physical s hs z hz.1) (fun s hs z hz=>W.signed s hs z hz.1) x xv z0 z1
 exact ⟨U,ux,fun z h=>(sub h).1,rev,res⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_mark_of_the_same_already_counted_mixed_physical_room_has_a_single_actual_signed_reflection_neighborhood_for_all_original_sharp_parameters_without_a_spacetime_point_at_its_missing_corner
