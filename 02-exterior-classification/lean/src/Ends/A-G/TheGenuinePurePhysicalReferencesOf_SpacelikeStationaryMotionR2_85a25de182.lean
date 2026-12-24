import C30RSeatEndsTheActualR20StokesIntegralEvaluatedOnItsPhysicalReadersReturnsTheFullSingleOriginalSourceFibreOutsideOneCompactSetR2
import C30RSeatEndsTheActualCountedOrdinarySourceOfEitherTimeDirectionSuppliesEveryLocalGeometricMaterialPriceOfTheOriginalStokesTestWithoutAFreeSpacetimeOrOrientationInputR5
open Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Both ordinary signs enter the very same signed count even when the
stationary vector itself is spacelike. The physical time test here is the
one on this source packet's null generator, not a timelikeness assumption
on the stationary Killing field. -/
theorem the_same_genuine_ordinary_end_of_either_time_orientation_actually_produces_one_fully_paid_positive_radius_reader_on_every_smaller_strip_for_the_original_global_branch_integral
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(i:edgeComponents R.sectionSet)
 (up:Bool)(ord:∀l∈i.val,l.val.point∈(if up then H.Hplus else H.Hminus))
 (D:PhysicalReferenceForOneOriginalMark R i)(paid:OriginalSameNativeOrdinarySourcePacket R i up D):
 ∃a>0,a≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<a→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
 classical
 let C:=↥i.val;let Q:=OrbitSpace H.flow H.outside
 letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 obtain ⟨ch,J,a,ap,au,man,area,motion,read,hgc,hc,vc,slope,zero,tile⟩:=
   the_actual_ordinary_R20_reference_in_either_direction_pays_its_own_complete_geometric_four_frame_prices_of_the_original_signed_test_at_every_represented_point R i up ord D paid
 letI :ChartedSpace (ℝ×ℝ) C:=ch
 letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,eq⟩:=i.property
 have good:=((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 have compact:IsCompact (i.val):=eq ▸ good
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
 letI :SecondCountableTopology C:=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=C)
 obtain ⟨α,ν,finite,areaν,gram,den,fw,bw,iso,mp,law⟩:=area
 refine ⟨a,ap,au,?_⟩
 intro r ra
 let x₀:=H.actualOrbitProjection (⟨R.nonempty.choose,R.nonempty.choose_spec⟩:R.sectionSet).val
 let b:=fun z:ℝ×C=>if rr:z.1∈Ioo (0:ℝ) D.a then D.b (⟨z.1,rr⟩,z.2) else x₀
 have wr(z:↥(Ioo (0:ℝ) D.a)×C):b (z.1.val,z.2)=D.b z:=dif_pos z.1.property
 let U: Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) r.val}
 let L:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) a}
 have incl:U⊆L:=fun z hz=>⟨hz.1,hz.2.trans ra⟩
 obtain ⟨G,h,v,gm,hm,vm,hc',vc',der,same⟩:=
   the_actual_continuous_material_graph_height_and_angular_slope_supply_their_own_Borel_section_and_scalar_writers_on_the_entire_positive_strip_of_the_real_count R i D r (ra.trans_le au)
     (fun z=>deriv (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) 0) (fun z=>J (z.1,D.h z,z.2))
     (hc.mono incl) (vc.mono incl) (hgc.mono incl) (fun z _=>read z) (fun z hz=>slope z (incl hz))
 refine ⟨ch,α,ν,b,G,h,v,wr,finite,law,gm,hm,vm,areaν,iso,motion,fw,bw,den,hc',vc',der,?_,?_,?_⟩
 · intro z rz;exact ⟨(same z rz).1,(same z rz).2.1⟩
 · intro e es k z rz za ze;exact zero b wr α bw e es k z (incl rz) za ze
 · intro q B₀ A O oo atl e K T capture
   exact tile r ra q B₀ A O oo atl e K α b T G h v fw bw wr same capture
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_ordinary_end_of_either_time_orientation_actually_produces_one_fully_paid_positive_radius_reader_on_every_smaller_strip_for_the_original_global_branch_integral
