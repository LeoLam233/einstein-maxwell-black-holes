import C30RSeatEndsTheActualUnitStokesIntegralOfTheBareOriginalSpacetimeCountsItsOwnFrozenPositiveBranchesUsingOnlyTheirRepresentedLocalFourFramesAndNoGlobalMaterialOwnershipAssumptionsR3
import C30RSeatEndsTheTruePositiveSignedMaterialFourFrameAndItsOriginalSectionGraphPayEveryGeometricReadOfTheSameNormalizedStokesTestAtEveryRepresentedSourcePointR5
import C30RSeatEndsTheSameNativeGraphHeightAndAngularSlopeOnTheActualPositiveMaterialStripSupplyTheirOwnBorelFunctionsOfTheOneNormalizedDegreeTest
open Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Data on one actual positive end of the distinguished section. Each chart
is independent of the Stokes window and each total function equals its
registered physical value on the actual positive strip. -/
def actualPositiveMaterialPricesForTheNormalizedSection
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H){i:edgeComponents R.sectionSet}
 (D:PhysicalReferenceForOneOriginalMark R i)(r:↥(Ioo (0:ℝ) D.a)):Prop:=
 let C:=↥i.val;let Q:=OrbitSpace H.flow H.outside
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(α:ActualOriginalAngleMetricAtlas C)(ν:Measure C)
   (b:ℝ×C→Q)(G:ℝ×C→R.sectionSet)(h v:ℝ×C→ℝ),letI:ChartedSpace (ℝ×ℝ) C:=ch
   (∀z:↥(Ioo (0:ℝ) D.a)×C,b (z.1.val,z.2)=D.b z) ∧
   IsFiniteMeasure ν ∧ SamePhysicalReferenceChartCount D.P.eval α ν ∧
   Measurable G ∧ Measurable h ∧ Measurable v ∧
   (∀j,ν.restrict (α.chart j).source=(α.localMeasure j).restrict (α.chart j).source) ∧
   (∀s,∃φ:C≃ₜC,(∀y,φ y=D.P.eval s y) ∧ α.Isometry φ) ∧
   ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×C=>D.P.eval z.1 z.2) ∧
   (∀j,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart j) (α.chart j).source) ∧
   (∀j,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart j).symm (α.chart j).target) ∧
   (∀j y,y∈(α.chart j).target→0<α.realDensity j y) ∧
   ContinuousOn h {z|z.1∈Ioo (0:ℝ) r.val} ∧ ContinuousOn v {z|z.1∈Ioo (0:ℝ) r.val} ∧
   (∀z:ℝ×C,z.1∈Ioo (0:ℝ) r.val→HasDerivAt (fun s=>h (z.1,D.P.eval s z.2)) (v z) 0) ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<r.val→(G (z.1.val,z.2)).val=D.g z ∧ h (z.1.val,z.2)=D.h (z.1.val,z.2)) ∧
   (∀(e:OpenPartialHomeomorph Q SpaceModel),ContMDiffOn CutModel NativeSpaceModel ∞ e e.source→
     ∀(l:C)(z:ℝ×C),z.1∈Ioo 0 r.val→z.2∈(α.chart l).source→b z∈e.source→
       let a:=originalEndTrueAngularProductRoom α l;ContDiffAt ℝ ∞ ((e∘b)∘a.symm) (a z)) ∧
   ∀(q:Q)(B₀ A:ActualSpatialMetricAtlas R.sectionSet)(O:Set R.sectionSet),IsOpen O →
      realSignedStokesAtlasesReadTheirOwnSpacetimeSection R B₀ A →
      ∀(e:OpenPartialHomeomorph Q SpaceModel)(K:Set SpaceModel)
        (T:∀j:↥{z:ℝ×C|z.1∈Ioo 0 r.val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 r.val),
        (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<r.val→D.b z∈e.symm '' K→∃j,(z.1.val,z.2)∈(T j).T.source)→
        originalSingleGeometricReadAtRepresentedMaterialPoints R D r q B₀ A O e K α b T G h v

/-- Evaluate the original signed integral on these rooms. The output counts
the original material source points parametrised by the actual subtype
(0,D.a), rather than arbitrary real extensions of the counting map. -/
theorem the_actual_global_integral_of_the_genuine_degree_one_section_gives_one_point_in_its_exact_original_positive_material_reference_fibre_away_from_a_compact_core_and_its_single_ADM_end
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
 (r:∀i,↥(Ioo (0:ℝ) (D i).a))(small:∀i,(r i).val<(D i).use)
 (joint:Function.Injective (fun z:((c:edgeComponents R.sectionSet) × {z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(r c).val})=>(D z.1).g z.2.val))
 (paid:∀i,actualPositiveMaterialPricesForTheNormalizedSection R (D i) (r i)):
 ∃K₀:Set (OrbitSpace H.flow H.outside),IsCompact K₀ ∧
  ∀q:OrbitSpace H.flow H.outside,q∉K₀→q∉H.actualOrbitProjection '' ((Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R)→
    ∃! z:(i:edgeComponents R.sectionSet)×(↥(Ioo (0:ℝ) (D i).a)×↥i.val),z.2.1.val<(r z.1).val ∧ (D z.1).b z.2=q:=by
 classical
 let I:=edgeComponents R.sectionSet
 let C:=fun i:I=>↥i.val
 let Y:=fun i:I=>ℝ×C i
 let Q:=OrbitSpace H.flow H.outside
 let Z:=fun i:I=>(↥(Ioo (0:ℝ) (D i).a)×C i)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI :∀i:I,MeasurableSpace (C i):=fun i=>borel (C i)
 letI :∀i:I,BorelSpace (C i):=fun _=>⟨rfl⟩
 letI :Nonempty R.sectionSet:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
 choose ch α ν b G h v origin nf law mg mh mv localν iso motion fw bk density hc vc slope same material tile using paid
 letI :∀i:I,ChartedSpace (ℝ×ℝ) (C i):=ch
 obtain ⟨B₀,A,O,K₀,ck,oo,apart,atlas,test⟩:=
   the_same_original_unit_Stokes_test_counts_the_zero_time_reference_points_from_their_own_local_four_frames_at_actual_material_points_without_further_global_support_or_injectivity_inputs R D r small joint
 refine ⟨K₀,ck,?_⟩
 intro q qk qa
 obtain ⟨e,W,f,K,qw,wo,inW,kc,kT,off,unit,degr,fs,bs,inv⟩:=test q qk qa α b origin
 have frozen(i:I)(j:actualSourceBranchFibre (D i) (r i).val q)(z:Z i)(rz:z.1.val<(r i).val)
    (angle:z.2∈((α i).chart j.val.2).source)(room:(D i).b z∈e.source):=
   material i e fs j.val.2 (z.1.val,z.2) ⟨z.1.property.1,rz⟩ angle ((origin i z).symm ▸ room)
 obtain ⟨T,disjoint,capture,conclude⟩:=inv frozen
 have price(i:I):=tile i q B₀ A (O i) (oo i) atlas e K (T i) (capture i)
 obtain ⟨u,ru,one⟩:=conclude ch ν h v G nf law mg mh mv localν iso motion fw bk density hc vc
    (fun i t ht y=>slope i (t,y) ht) same price
 let embed:((i:I)×Z i)→((i:I)×Y i):=fun z=>⟨z.1,(z.2.1.val,z.2.2)⟩
 have lift: u.2.1∈Ioo (0:ℝ) (D u.1).a:=⟨ru.1.1,ru.1.2.trans (r u.1).property.2⟩
 let w:Z u.1:=(⟨u.2.1,lift⟩,u.2.2)
 refine ⟨⟨u.1,w⟩,⟨ru.1.2,(origin u.1 w).symm.trans ru.2⟩,?_⟩
 rintro ⟨j,z⟩ ⟨rz,bz⟩
 have eq:embed ⟨j,z⟩=u:=one (embed ⟨j,z⟩) ⟨⟨z.1.property.1,rz⟩,(origin j z).trans bz⟩
 rcases u with ⟨i,raw⟩
 dsimp only [embed] at eq
 obtain rfl:j=i:=congrArg Sigma.fst eq
 have sub:(z.1.val,z.2)=raw:=eq_of_heq (Sigma.mk.inj_iff.mp eq).2
 have radius:z.1.val=raw.1:=congrArg (fun u:ℝ×C j=>u.1) sub
 have angle:z.2=raw.2:=congrArg (fun u:ℝ×C j=>u.2) sub
 exact congrArg (Sigma.mk j) (Prod.ext (Subtype.ext radius) angle)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_global_integral_of_the_genuine_degree_one_section_gives_one_point_in_its_exact_original_positive_material_reference_fibre_away_from_a_compact_core_and_its_single_ADM_end
