import C30RSeatEndsTheOneOwnedStokesRosterKeepsEveryWholeOrdinaryMixedOrPartlyMissingSourceInEveryOpenWindowOfItsOwnSeparatedOriginalLabelsOnAUniformPositiveWidthR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Injectivity is asserted on the original spacetime section, not
on the orbit projections of the zero-clock references, whose sheet number
is what the signed integral must compute. -/
theorem all_three_original_counting_sources_are_jointly_one_to_one_on_the_actual_acausal_section_at_sufficient_depth
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{U:Set (edgeOf R.sectionSet)}
 {b:U→H.originalPhysicalSeparatedDoubleSurface}{B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val}
 (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
 (owned:∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c))
 (one:∀c,∃s>0,s≤(D c).use ∧ InjOn (D c).g {z|z.1.val<s}):
 ∃v:∀c,↥(Ioo (0:ℝ) (D c).a),(∀c,(v c).val<(D c).use) ∧
  Function.Injective (fun z:((c:edgeComponents R.sectionSet) × {z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(v c).val})=>(D z.1).g z.2.val):=by
 classical
 let L:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x:=fun x hx=>Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
 let ι:=originalActualExteriorCanonicalInterior H.outside L
 obtain ⟨V,win,apart,_⟩:=the_real_original_marked_section_and_its_native_packets_produce_disjoint_open_label_ownership_of_all_deep_source_points_with_one_compact_projected_remainder R D
 choose a ap au intol using fun c=>every_actual_material_source_of_the_one_signed_Stokes_roster_owns_all_its_deep_points_in_each_open_separated_window_containing_its_own_original_component R c (D c) (owned c) L (V c) (win c).1 (fun y=>(win c).2 y.val y.property)
 choose s sp su si using one
 let r:=fun c=>(min (a c) (s c))/2
 have pos(c):0<r c:=half_pos (lt_min (ap c) (sp c))
 have small(c):r c<a c ∧ r c<s c:=by
   have hh:=half_lt_self (lt_min (ap c) (sp c))
   exact ⟨hh.trans_le (min_le_left _ _),hh.trans_le (min_le_right _ _)⟩
 let v:=fun c=>(⟨r c,pos c,(small c).1.trans_le ((au c).trans (D c).bound)⟩:Ioo (0:ℝ) (D c).a)
 refine ⟨v,fun c=>(small c).1.trans_le (au c),?_⟩
 rintro ⟨i,⟨z,rz⟩⟩ ⟨j,⟨w,rw⟩⟩ same
 change (D i).g z=(D j).g w at same
 have sameLabel:i=j:=by
   by_contra ne
   have left:ι ((D i).g z)∈V i:=intol i z (rz.trans (small i).1)
   have right:ι ((D j).g w)∈V j:=intol j w (rw.trans (small j).1)
   exact Set.disjoint_left.mp (apart ne) left (same.symm ▸ right)
 subst j
 have eq:z=w:=si i (rz.trans (small i).2) (rw.trans (small i).2) same
 cases eq
 rfl

/-- If a deep material point really projects into the chosen Stokes window,
the unique component covering that point is its own.  This gives the
forward support identity as well as the backwards covering; no local or
global inverse of the angular recut is hypothesized. -/
theorem the_actual_forward_material_points_over_the_normalized_test_land_in_their_own_requested_open_Stokes_room_and_read_their_original_zero_time_projection
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
 (v:∀c,↥(Ioo (0:ℝ) (D c).a))(vu:∀c,(v c).val<(D c).use)
 (one:Function.Injective (fun z:((c:edgeComponents R.sectionSet) × {z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(v c).val})=>(D z.1).g z.2.val))
 (W:Set (OrbitSpace H.flow H.outside))(O:edgeComponents R.sectionSet→Set R.sectionSet)
 (cover:∀p:R.sectionSet,H.actualOrbitProjection p.val∈W→∃i,p∈O i ∧ ∃z:↥(Ioo (0:ℝ) (D i).a)×↥i.val,z.1.val<(v i).val ∧ (D i).g z=p.val):
 ∀i (z:↥(Ioo (0:ℝ) (D i).a)×↥i.val)(hr:z.1.val<(v i).val),
 let w:=(z.1,(D i).P.eval (-(D i).h (z.1.val,z.2)) z.2)
 let p:R.sectionSet:=⟨(D i).g z,((D i).present z (hr.trans (vu i))).1⟩
 (D i).b w∈W→p∈O i ∧ H.actualOrbitProjection p.val=(D i).b w:=by
 classical
 intro i z hr w p hW
 have orbit:H.actualOrbitProjection p.val=(D i).b w:=((D i).present z (hr.trans (vu i))).2
 obtain ⟨j,jo,z',r',same⟩:=cover p (orbit.symm ▸ hW)
 let T:=(c:edgeComponents R.sectionSet) × {z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(v c).val}
 have hit:(⟨j,⟨z',r'⟩⟩:T)=⟨i,⟨z,hr⟩⟩:=one same
 have ej:j=i:=congrArg (fun v:T=>v.1) hit
 exact ⟨ej ▸ jo,orbit⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_three_original_counting_sources_are_jointly_one_to_one_on_the_actual_acausal_section_at_sufficient_depth
#print axioms EMClassification.C30RSeatEnds.the_actual_forward_material_points_over_the_normalized_test_land_in_their_own_requested_open_Stokes_room_and_read_their_original_zero_time_projection
