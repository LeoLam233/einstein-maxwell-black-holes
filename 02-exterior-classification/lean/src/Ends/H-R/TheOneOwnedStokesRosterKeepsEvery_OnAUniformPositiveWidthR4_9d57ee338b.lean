import C30RSeatEndsTheSameOriginalDegreeOneSectionHasOneActualCountingRosterOfOneToOneMaterialSourcesInAllOrdinaryWhollyReachedAndPartlyMissingComponentsCoveringTheEntireRealStokesSupportR2
import C30RSeatEndsTheOriginalClosedMaterialRecutWithAllAngularlyLocalLabelExhaustionsEntersItsOwnEntireSeparatedCountingWindowAtEverySufficientlySmallRadiusEvenAtDoublePhysicalEventsR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem every_actual_material_source_of_the_one_signed_Stokes_roster_owns_all_its_deep_points_in_each_open_separated_window_containing_its_own_original_component
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{U:Set (edgeOf R.sectionSet)}
 {b:U→H.originalPhysicalSeparatedDoubleSurface}{B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val}
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (owned:OriginalConcreteSourceOfItsMarkedComponent R P U b B c D)
 (L:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
 (V:Set (ActualS1OriginalLabel H))(op:IsOpen V)(marks:∀y:↥c.val,y.val.val∈V):
 ∃a>0,a≤D.use ∧ ∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<a→ originalActualExteriorCanonicalInterior H.outside L (D.g z)∈V:=by
 classical
 letI :LocallyConnectedSpace ↥c.val:=the_actual_whole_marked_component_of_the_original_degree_section_is_locally_connected_in_its_own_intrinsic_topology R c
 have material (a:ℝ)(ap:0<a)(G:ℝ×↥c.val→M)
   (gc:ContinuousOn G (Ico 0 a×ˢuniv))(edge:∀y:↥c.val,G (0,y)=y.val.val.point)
   (entered:∀z∈Ioo (0:ℝ) a×ˢ(univ:Set ↥c.val),G z∈H.outside)
   (reader:∀y:↥c.val,∀N∈𝓝 y,∀q>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
     ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<q ∧ ∃z∈N,G (r,z)=p.val)
   (read:∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<D.use→(D.g z).val=G (z.1.val,z.2)):
   ∃s>0,s≤D.use ∧ ∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<s→ originalActualExteriorCanonicalInterior H.outside L (D.g z)∈V:=by
   obtain ⟨s,sp,all⟩:=angularly_local_material_exhaustion_of_a_true_component_also_places_its_whole_positive_recut_in_any_original_open_window_of_its_separated_labels R c a ap G gc edge entered reader L V op marks
   refine ⟨min s D.use,lt_min sp.1 D.positive,min_le_right _ _,?_⟩
   intro z rz
   exact all z.1.val ⟨z.1.property.1,rz.trans_le (min_le_left _ _)⟩ z.2 (D.g z) (read z (rz.trans_le (min_le_right _ _)))
 rcases owned with ⟨up,ord,p⟩|⟨inside,p⟩|⟨seen,miss,p⟩
 · obtain ⟨ch,u,V₀,N,a,ap,da,man,ps,us,vs,rim,rb,rg,doc,act,room,hg,area,sign,one,all⟩:=p
   exact all L V op marks
 · obtain ⟨d,a,h,w,t,u,G,F,i,ar,ad,us,pf,ph,hp,wc,arows,push,j0,rb,loc,tc,gc,rim,val,covar,rg,one,last⟩:=p
   have doc(z:ℝ×↥c.val)(rz:z∈Ioo (0:ℝ) a×ˢ(univ:Set ↥c.val)):G z∈H.outside:=by
     obtain ⟨p,pm,eq⟩:=(val z rz).2.1
     exact eq ▸ p.property
   exact material a ar.1 G gc rim doc last (fun z rz=>rg z (lt_of_lt_of_eq rz us))
 · obtain ⟨T,a,κ,F,G,d,tp,aa,kp,eq,rate,read,period,dp,inc,fly,each,patch,ε,ep,ed,h,g,hc,gc,rim,val,cover,pf,ph,us,ad,rb,rg⟩:=p
   apply material ε ep g gc rim _ _ rg
   · intro z rz
     obtain ⟨p,pm,same⟩:=(val z rz).2.1
     exact same ▸ p.property
   · intro y N yn v vp
     filter_upwards [cover y N yn v vp] with l hl
     intro p lp ps
     obtain ⟨r,rr,z,zn,same⟩:=hl p lp ps
     exact ⟨r,⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩,rr.2.trans_le (min_le_right _ _),z,zn,same⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_material_source_of_the_one_signed_Stokes_roster_owns_all_its_deep_points_in_each_open_separated_window_containing_its_own_original_component
