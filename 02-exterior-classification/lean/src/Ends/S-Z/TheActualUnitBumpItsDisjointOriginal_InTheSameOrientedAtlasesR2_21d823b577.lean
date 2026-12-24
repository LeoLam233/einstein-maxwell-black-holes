import C30RSeatEndsTheGlobalSignedOneAndEveryActualFrozenReferenceSignUseOneAndTheSameOriginalSectionAndReceivingAtlasR3
import C30RSeatEndsTheOneSignedTestOnTheGenuineDegreeSectionCanBePutSimultaneouslyInsideEveryActualInverseBranchWindowAndOutsideAllUnservedOriginalPointsBeforeCountingR4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem registered_scalar_is_zero_outside_its_own_test
    {X Q:Type*}[TopologicalSpace X][Nonempty X][MeasurableSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(e:OpenPartialHomeomorph Q SpaceModel)
    (f:SpaceModel→ℝ)(K:Set SpaceModel)(off:∀z∉K,f z=0):
    ∀p:X,π p∉e.symm '' K→actualOriginalProjectionLocalSignedScalar A π e f p=0:=by
  intro p hp
  by_cases v:π p∈e.source
  · have nk:e (π p)∉K:=fun h=>hp ⟨e (π p),h,e.left_inv v⟩
    have vr:actualOriginalProjectionWriting A (e∘π) p (A.chart p p)=e (π p):=by
      change e (π ((A.chart p).symm (A.chart p p)))=e (π p)
      rw [(A.chart p).left_inv (A.memSource p)]
    have vv:p∈π⁻¹' e.source:=v
    simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_mem vv,actualOriginalProjectionGlobalSignedScalar,
      actualOriginalSignedPiolaScalar,vr,off _ nk,mul_zero,zero_div]
  · have vv:p∉π⁻¹' e.source:=v
    simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_notMem vv,Pi.zero_apply]

theorem the_actual_unit_bump_its_disjoint_original_branch_readers_and_the_physical_sign_of_every_frozen_reference_are_all_registered_in_one_and_the_same_pair_of_oriented_atlases
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
    (v:∀c,↥(Ioo (0:ℝ) (D c).a))(small:∀c,(v c).val<(D c).use):
    let Q:=OrbitSpace H.flow H.outside;let E:=edgeComponents R.sectionSet;let X:=R.sectionSet
    let ι:=fun z:X=>z.val.val;let π:X→Q:=fun z=>H.actualOrbitProjection z.val
    let rem:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃(B A:ActualSpatialMetricAtlas X)(charts:Set (OpenPartialHomeomorph Q SpaceModel))
      (O:E→Set X)(K₀:Set Q),
    IsCompact K₀ ∧ (∀i,IsOpen (O i)) ∧ Pairwise (fun i j=>Disjoint (O i) (O j)) ∧
    (∀i y,(D i).b (v i,y)∈K₀) ∧
      (∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det) ∧
      (∀e∈charts,
    ∀(j:SpaceTimeModel→M)(χ:SpaceModel→X)(f:SpaceModel→H.actualOutsideOpen)(h:SpaceModel→ℝ)(x:SpaceModel)
      (ζ:ℝ)(u:ℝ→SpaceModel),let p:=χ x;let r:=ι p;let z:=restTimeWrittenSlice 0 x
      h x=0→DifferentiableAt ℝ h x→ContinuousAt χ x→DifferentiableAt ℝ ((B.chart p)∘χ) x→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ j z→Injective (mfderiv NativeSpaceTimeModel STModel j z)→
      ContMDiffAt NativeSpaceModel STModel ∞ f x→H.actualOrbitProjection (f x)∈e.source→
      ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (h y) y))→
      ((fun y=>(f y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y))→
      u 0=x→DifferentiableAt ℝ u 0→
      ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (u t)))→
      ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x→
      ((∃d:M→ℝ, MDifferentiableAt STModel RModel d r ∧
         (0:ℝ)<(mfderiv STModel RModel d r (H.timeDirection r) : ℝ) ∧
         0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
        FutureCausal H.g H.timeDirection (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)))→
      ∃k:ℝ,0<k ∧ (fderiv ℝ (fun v:SpaceModel=>e (H.actualOrbitProjection (f v))) x).det=
        k*(fderiv ℝ ((A.chart p)∘χ) x).det) ∧
    ∀q:Q,q∉K₀→q∉H.actualOrbitProjection '' rem→
    ∀windows:∀i:E,actualSourceBranchFibre (D i) (v i).val q → Set (↥(Ioo (0:ℝ) (D i).a)×↥i.val),
    (∀i j, IsOpen (windows i j) ∧ j.val∈windows i j)→
    ∃(e:OpenPartialHomeomorph Q SpaceModel)(W:Set Q)(f:SpaceModel→ℝ)(K:Set SpaceModel),
      e∈charts ∧ q∈e.source ∧ q∈W ∧ IsOpen W ∧
      (∀i,HasNativeInverseReadersInside (D i) (v i).val q W (windows i)) ∧
      ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆e.target ∧ (∀z∉K,f z=0) ∧
      (∀z,0≤f z) ∧ 0<f (e q) ∧ (∫z,f z)=1 ∧
      let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar A π e f
      L⊆W ∧ (∀p,π p∉L→F p=0) ∧ (∫p,F p ∂A.volume)=1 ∧
      Disjoint (π '' {p | ∀i,p∉O i}) L ∧
      ∀p:X,π p∈W→∃i,p∈O i ∧ ∃z,z.1.val<(v i).val ∧ z.1.val<(D i).use ∧ (D i).g z=p.val :=by
  classical
  intro Q E X ι π rem
  letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨B,A,charts,cv,degree,sign,frozen⟩:=the_actual_degree_one_integral_and_the_positive_reference_sign_at_each_registered_material_event_use_one_and_the_same_original_section_and_recipient_atlas R
  obtain ⟨_,_,O,K₀,kc,org,dis,rim,room⟩:=on_the_actual_signed_section_has_one_normalized_test_inside_all_specified_material_angular_windows_of_every_old_inverse_branch_with_all_contributing_source_points_owned_by_their_original_components R D v small
  refine ⟨B,A,charts,O,K₀,kc,org,dis,rim,sign,frozen,?_⟩
  intro q qk qf win good
  obtain ⟨_,W,_,_,_,_,qw,wo,branches,_,_,_,_,_,_,_,_,_,_,_,actual⟩:=room q qk qf win good
  obtain ⟨e,ee,qe⟩:=cv q
  obtain ⟨U,ou,eq,Ue,normalize⟩:=degree q e ee qe
  let W':=U∩(e.target∩e.symm ⁻¹' W)
  have ox:IsOpen W':=ou.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target wo)
  have center:e q∈W':=⟨eq,e.map_source qe,Eq.mpr (congrArg (fun z => z∈W) (e.left_inv qe)) qw⟩
  obtain ⟨f,K,fs,compact,inside,off,pos,hit,unit⟩:=originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room W' ox (e q) center
  have sub:e.symm '' K⊆W:=by rintro _ ⟨z,h,rfl⟩;exact (inside h).2.2
  refine ⟨e,W,f,K,ee,qe,qw,wo,branches,fs,compact,fun x h=>Ue (inside h).1,off,pos,hit,unit,sub,registered_scalar_is_zero_outside_its_own_test _ _ _ _ _ off,?_,?_,actual⟩
  · exact (normalize f K fs compact (fun _ h=>(inside h).1) off).trans unit
  · apply disjoint_left.mpr
    rintro _ ⟨p,no,rfl⟩ armed
    obtain ⟨i,h, _⟩:=actual p (sub armed)
    exact no i h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_unit_bump_its_disjoint_original_branch_readers_and_the_physical_sign_of_every_frozen_reference_are_all_registered_in_one_and_the_same_pair_of_oriented_atlases
