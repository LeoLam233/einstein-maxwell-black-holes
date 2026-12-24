import C30RSeatEndsTheActualCompactAngularBodyAndTruePositiveRadialWritersPropagateTheNativeDiagonalCurvaturePriceToEveryStationaryTranslateWithoutChangingThePhysicalEndR3
import C30RSeatEndsTheSameTwoActualOrthogonalNullAxesAndTheirPositivePairingForceTheRealBalancedDiagonalConormalToBeStrictlyTimelikeAtTheActualOrVirtualAngularFootR5
import C30RSeatEndsTheZeroSectionOfTheActualCompletedNondegenerateNormalRoomIsTotallyGeodesicForItsOwnPhysicalMetricFromTheTwoUnchangedAngularAxisTracesR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]



theorem every_counted_ordinary_nondegenerate_physical_end_has_bounded_mean_curvature_on_every_genuine_stationary_translate_of_its_actual_balanced_time_level
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
    (T:ℝ)(hp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
    letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    let X:=fun (i:↥c.val)=>((fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,(chartAt (ℝ×ℝ) i).symm z.2.2))∘actualSingleNullCollarRead)∘gncActualLogQuadrant κ
    let foot:=fun (i:↥c.val)(r:ℝ)(y:↥c.val)=>nativeArmNormalCoord i ((r,r),y)
    ActualOriginalTubeUniformTimeLevelCurvature H X foot:=by
 classical
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥c.val:=model.2.1
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 intro Q J X foot
 apply every_actual_compact_angular_zero_sheet_with_its_own_smooth_two_axis_material_metrics_has_uniform_mean_curvature_at_positive_radius_in_all_its_stationary_translates H X foot
 · intro i
   let diag:ℝ×↥c.val→(ℝ×ℝ)×↥c.val:=fun z=>((z.1,z.1),z.2)
   have dc:Continuous diag:=(continuous_fst.prodMk continuous_fst).prodMk continuous_snd
   have nc:ContinuousAt (nativeArmNormalCoord i) (diag (0,i)):=nativeArmNormalCoord_continuousAt i _ (mem_chart_source _ i)
   exact nc.comp (f:=diag) dc.continuousAt
 · intro i r y rp
   obtain ⟨a,b,c'⟩:=nativeArmNormalCoord_values i ((r,r),y)
   exact ⟨a.symm ▸ rp,b.symm ▸ rp⟩
 · intro i
   obtain ⟨U,hit,G,F₀,sm,det,read,rows,normal,screen,tot⟩:=
     the_same_counted_positive_gravity_ordinary_end_has_a_totally_geodesic_angular_zero_section_in_its_own_nonsingular_two_axis_metric_and_charged_extension R c up T hp D ch u V N κ kp model i
   have z:foot i 0 i∈U:=by simpa only [foot,nativeArmNormalCoord,zero_smul,zero_add] using hit
   exact ⟨G,U,U.isOpen,z,fun a b=>(sm a b).1,fun w hw=>(det w hw).ne,fun w hw za zb=>(read w hw za zb).1,
    (a_normalized_positive_gravity_ordinary_room_has_a_timelike_geometric_diagonal_at_its_true_angular_zero_section G U (foot i 0 i) (nativeArmNormalCoord_values i ((0,0),i)).2.1 (det _ z).ne κ T normal).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_counted_ordinary_nondegenerate_physical_end_has_bounded_mean_curvature_on_every_genuine_stationary_translate_of_its_actual_balanced_time_level
