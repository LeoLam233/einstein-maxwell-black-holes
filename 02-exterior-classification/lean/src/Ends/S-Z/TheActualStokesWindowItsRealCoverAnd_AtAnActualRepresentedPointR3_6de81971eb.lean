import C30RSeatEndsTheActualR20StokesTestBuildsAllInverseSheetsOfItsNamedZeroTimeMapsFromTheirOwnLocalCoordinatesAndCountsThemByTheOrdinaryPhysicalMaterialRoomsR4
import C30RSeatEndsTheFullSignedRosterOfAllThreeActualEndTypesHasASingleJointlyOneToOneDeepParametrizationOfTheOldSectionAndIdentifiesEveryContributingPointOnItsOwnPositiveReferenceBranchR3
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A single differential reading at an *actually represented* point in the old section.
There is no auxiliary set of points supporting every inverse sheet. -/
def originalSingleGeometricReadAtRepresentedMaterialPoints
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {i:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R i)
 (r:↥(Ioo (0:ℝ) D.a))(q:OrbitSpace H.flow H.outside)
 (B₀ A:ActualSpatialMetricAtlas R.sectionSet)
 (O:Set R.sectionSet)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)(K:Set SpaceModel)
 (α:ActualOriginalAngleMetricAtlas ↥i.val)(b:ℝ×↥i.val→OrbitSpace H.flow H.outside)
 (T:∀j:↥{z:ℝ×↥i.val|z.1∈Ioo 0 r.val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 r.val)
 (G:ℝ×↥i.val→R.sectionSet)(h v:ℝ×↥i.val→ℝ):Prop:=
 let X:=R.sectionSet;let Y:=ℝ×↥i.val
 ∀z:Y,z.1∈Ioo 0 r.val→G z∈O→H.actualOrbitProjection (G z).val∈e.symm '' K→
 ∃(p:X)(c:OpenPartialHomeomorph X SpaceModel)(U K₀:Set SpaceModel)
    (j:↥{z:Y|z.1∈Ioo 0 r.val ∧ b z=q})(l:↥i.val),
   let a:=originalEndTrueAngularProductRoom α l
   let old:=c.source∩c ⁻¹' U
   G z∈old ∧ IsOpen U ∧ U⊆c.target ∧ old⊆O ∧ U⊆K₀ ∧ IsCompact K₀ ∧ K₀⊆a.target ∧
   (∀u∈K₀,(physicalDegreeRadiusAngleLinear u).1∈Ioo 0 r.val) ∧
   OriginalR20GeometricMaterialTile R B₀ A e p c U α D.P l (T j).angle (T j).T G h v

theorem the_true_covered_Stokes_window_and_the_jointly_injective_material_sources_give_all_the_actual_branch_ownership_and_global_support_shelf_from_the_single_local_geometric_read
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
 (r:∀i,↥(Ioo (0:ℝ) (D i).a)) (q:OrbitSpace H.flow H.outside)
 (B₀ A:ActualSpatialMetricAtlas R.sectionSet)
 (O:edgeComponents R.sectionSet→Set R.sectionSet)
 (apart:Pairwise (fun i j=>Disjoint (O i) (O j)))
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)(K:Set SpaceModel)
 (cover:∀x:R.sectionSet,H.actualOrbitProjection x.val∈e.symm '' K→∃i,x∈O i ∧
    ∃z:↥(Ioo (0:ℝ) (D i).a)×↥i.val,z.1.val<(r i).val ∧ (D i).g z=x.val)
 (one:Function.Injective (fun z:((c:edgeComponents R.sectionSet) × {z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(r c).val})=>(D z.1).g z.2.val))
 (i:edgeComponents R.sectionSet)(α:ActualOriginalAngleMetricAtlas ↥i.val)
 (b:ℝ×↥i.val→OrbitSpace H.flow H.outside)
 (T:∀j:↥{z:ℝ×↥i.val|z.1∈Ioo 0 (r i).val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 (r i).val)
 (G:ℝ×↥i.val→R.sectionSet)(h v:ℝ×↥i.val→ℝ)
 (same:∀z:↥(Ioo (0:ℝ) (D i).a)×↥i.val,z.1.val<(r i).val→(G (z.1.val,z.2)).val=(D i).g z)
 (read:originalSingleGeometricReadAtRepresentedMaterialPoints R (D i) (r i) q B₀ A (O i) e K α b T G h v):
 nativeMarkedGeometricCoverageForOneOriginalStokesWriter R (D i) (r i) q B₀ A (O i) e K α b T G h v:=by
 classical
 let Y:=ℝ×↥i.val
 let V : edgeComponents R.sectionSet → Type _ := fun c=>{z:↥(Ioo (0:ℝ) (D c).a)×↥c.val // z.1.val<(r c).val}
 let material : Sigma V → H.outside := fun z=>(D z.1).g z.2.val
 have injAll:Injective material:=one
 let box:=Ioo (0:ℝ) (r i).val
 let E:Set Y:={z|z.1∈box}
 let lift:(z:Y)→z.1∈box→V i:=fun z hz=>
   ⟨(⟨z.1,hz.1,hz.2.trans (r i).property.2⟩,z.2),hz.2⟩
 have rep(z:Y)(hz:z.1∈box):(G z).val=(D i).g (lift z hz).val:=same (lift z hz).val hz.2
 have inj:InjOn G E:=by
   intro u hu w hw eq
   have hits:(⟨i,lift u hu⟩:Sigma V)=⟨i,lift w hw⟩:=
     @injAll (⟨i,lift u hu⟩:Sigma V) (⟨i,lift w hw⟩:Sigma V) ((rep u hu).symm.trans ((congrArg Subtype.val eq).trans (rep w hw)))
   have sr:lift u hu=lift w hw:=eq_of_heq (Sigma.mk.inj_iff.mp hits).2
   exact congrArg (fun z:V i=>(z.val.1.val,z.val.2)) sr
 refine ⟨?_,?_⟩
 · intro z hz hzK
   obtain ⟨j,own,w,rw,gw⟩:=cover (G z) hzK
   have hits:(⟨j,⟨w,rw⟩⟩:Sigma V)=⟨i,lift z hz⟩:=
     @injAll (⟨j,⟨w,rw⟩⟩:Sigma V) (⟨i,lift z hz⟩:Sigma V) (gw.trans (rep z hz))
   have ij:j=i:=congrArg Sigma.fst hits
   exact ij ▸ own
 · intro x xo hx
   obtain ⟨j,jw,w,rw,gw⟩:=cover x hx
   have ij:j=i:=by
     by_contra ne
     exact Set.disjoint_left.mp (apart ne) jw xo
   subst j
   let z:Y:=(w.1.val,w.2)
   have equal:G z=x:=Subtype.ext ((same w rw).trans gw)
   have rz:z.1∈box:=⟨w.1.property.1,rw⟩
   obtain ⟨p,c,U,K₀,j,l,old,uo,ct,inside,uk,ck,tar,rad,tile⟩:=
     read z rz (equal.symm ▸ xo) (equal.symm ▸ hx)
   let a:=originalEndTrueAngularProductRoom α l
   refine ⟨p,c,U,K₀,j,l,E,equal ▸ old,uo,ct,inside,uk,ck,tar,rad,?_,inj,?_,tile⟩
   · intro y hy
     have coord:(physicalDegreeRadiusAngleLinear (a y)).1=y.1:=congrArg Prod.fst (a.left_inv hy.1)
     change y.1∈Ioo 0 (r i).val
     rw [←coord]
     exact rad (a y) (uk hy.2)
   · intro k y support
     obtain ⟨u,uk',eq⟩:=support
     have src:=eq ▸ (T k).T.map_target ((T k).covers uk')
     exact ((T k).domain _ src).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_covered_Stokes_window_and_the_jointly_injective_material_sources_give_all_the_actual_branch_ownership_and_global_support_shelf_from_the_single_local_geometric_read
