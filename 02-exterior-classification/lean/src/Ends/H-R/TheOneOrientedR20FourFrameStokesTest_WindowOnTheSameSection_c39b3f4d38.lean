import C30RSeatEndsTheSameOriginalSignedDegreeKeepsItsOneActualCoorientedPhysicalAtlasAndPositiveFourFrameAtEveryOriginalStationaryClockOfEveryReceivingChartR2
import C30RSeatEndsOneActualOldSectionEventDeterminesTheHandednessOfItsFrozenPhysicalStationaryProjectionIntoTheSameSignedDegreeRoomR4
import C30RSeatEndsTheActualUnitBumpItsDisjointOriginalBranchReadersAndThePhysicalSignOfEveryFrozenReferenceAreAllRegisteredInTheSameOrientedAtlasesR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford MeasureTheory
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Each normalized test is taken in the same registered pair of atlases
as the pointwise physical sign computation on every frozen lift.  On a
future material time column the old section owns its conormal, by its
cooriented interior; no common stationary time or sign equality is input. -/
private theorem original_native_degree_atlas_and_all_smooth_receiving_projections_together
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let X:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside
    let ι:=fun x:X=>x.val.val;let π:=fun x:X=>H.actualOrbitProjection x.val
    letI : Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃(B A:ActualSpatialMetricAtlas X)(E:Set (OpenPartialHomeomorph Q SpaceModel)),
      (∀q:Q,∃e∈E,q∈e.source) ∧
      (∀q:Q,∀e∈E,q∈(e:OpenPartialHomeomorph Q SpaceModel).source→
        ∃O:Set SpaceModel,IsOpen O ∧ e q∈O ∧ O⊆e.target ∧
          ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆O→(∀z∉K,f z=0)→
            (∫v,actualOriginalProjectionLocalSignedScalar A π e f v ∂A.volume)=∫z,f z) ∧
      (∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det) ∧
      (∀e∈E,ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
         ∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
            (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p)) ∧
      ∀e∈E,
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
        k*(fderiv ℝ ((A.chart p)∘χ) x).det:=by
  classical
  intro X Q ι π
  letI : Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨B,A,ε,E,sq,_,_,_,sign,⟨o,s,P,ss,si,_,flip,_,sm,vol,owned,flow,coor,rank,_,cd⟩,cover,_,degree⟩:=
    R.the_same_signed_degree_one_on_the_true_original_section_retains_the_full_smooth_stationary_product_and_the_actual_cooriented_source_and_receiving_four_frames_at_all_reference_events
  refine ⟨B,A,E,cover,degree,sign,fun e he=>⟨(sm e he).1,(sm e he).2,cd e he⟩,?_⟩
  intro e he j χ f h x ζ u p r z hz hs hc hd js ij fs ex old ref uz du action gs material
  have center:r=j z:=by
    have hh:=old.self_of_nhds
    change ι (χ x)=j (restTimeWrittenSlice (h x) x) at hh
    simpa only [hz] using hh
  have ready : ∃d:M→ℝ, MDifferentiableAt STModel RModel d r ∧
      (0:ℝ)<(mfderiv STModel RModel d r (H.timeDirection r) : ℝ) ∧
      0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0) := by
    rcases material with done|forward
    · exact done
    obtain ⟨O,d,op,ro,ds,positive,zero⟩:=(R.interior p.val p.property).2
    have dr : MDifferentiableAt STModel RModel d r :=
      (ds.contMDiffAt (op.mem_nhds ro)).mdifferentiableAt one_ne_zero
    have oj:j z∈O:=center ▸ ro
    have dj:MDifferentiableAt STModel RModel d (j z):=center ▸ dr
    have td:=H.timelike_direction r
    refine ⟨d,dr,positive r ro _ ⟨td.le,td⟩,?_,?_⟩
    · have fwd:=positive (j z) oj _ forward
      let v:=eAxis 0
      have eq : fderiv ℝ (d∘j) z (ζ • v) = mfderiv STModel RModel d (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z v) := by
        have deriv := mfderiv_comp z dj (js.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at deriv
        have step := congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (ζ • v)) deriv
        apply step.trans
        change (mfderiv STModel RModel d (j z)) ((mfderiv NativeSpaceTimeModel STModel j z) (ζ • v)) = _
        exact congrArg (fun w : TangentSpace STModel (j z) => mfderiv STModel RModel d (j z) w) ((mfderiv NativeSpaceTimeModel STModel j z).map_smul ζ v)
      change (0:ℝ)<mfderiv STModel RModel d (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z v) at fwd
      rw [←eq,map_smul,smul_eq_mul] at fwd
      exact fwd
    · have t:Tendsto (fun w:SpaceModel=>(χ w).val) (𝓝 x) (𝓝 p.val) :=
        (continuous_subtype_val.continuousAt.comp_of_eq hc rfl).tendsto
      filter_upwards [t.eventually zero] with w hw
      exact hw.mp (χ w).property
  obtain ⟨d,dr,dp,dj,dg⟩:=ready
  exact the_same_actual_old_section_event_and_its_own_defining_scalar_give_the_full_frozen_reference_determinant_as_a_positive_multiple_of_its_native_oriented_source_Jacobian H o B A ι P ε sq flip coor rank s ss si owned flow e (sm e he).1 (sm e he).2 (vol e he) j χ f h x ζ u d hz hs hc hd js ij fs ex old ref uz du action gs dr dp dj dg

private theorem signed_room_scalar_vanishes_off_its_own_marked_test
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

theorem the_actual_R20_degree_one_test_with_all_its_recorded_disjoint_inverse_branch_windows_has_its_own_smooth_receiving_projection_and_four_dimensional_orientation_everywhere_on_its_real_target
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
      (∀e∈charts,ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
         ∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
            (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p)) ∧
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
  obtain ⟨B,A,charts,cv,degree,sign,diffProj,frozen⟩:=original_native_degree_atlas_and_all_smooth_receiving_projections_together R
  obtain ⟨_,_,O,K₀,kc,org,dis,rim,room⟩:=on_the_actual_signed_section_has_one_normalized_test_inside_all_specified_material_angular_windows_of_every_old_inverse_branch_with_all_contributing_source_points_owned_by_their_original_components R D v small
  refine ⟨B,A,charts,O,K₀,kc,org,dis,rim,sign,diffProj,frozen,?_⟩
  intro q qk qf win good
  obtain ⟨_,W,_,_,_,_,qw,wo,branches,_,_,_,_,_,_,_,_,_,_,_,actual⟩:=room q qk qf win good
  obtain ⟨e,ee,qe⟩:=cv q
  obtain ⟨U,ou,eq,Ue,normalize⟩:=degree q e ee qe
  let W':=U∩(e.target∩e.symm ⁻¹' W)
  have ox:IsOpen W':=ou.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target wo)
  have center:e q∈W':=⟨eq,e.map_source qe,Eq.mpr (congrArg (fun z => z∈W) (e.left_inv qe)) qw⟩
  obtain ⟨f,K,fs,compact,inside,off,pos,hit,unit⟩:=originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room W' ox (e q) center
  have sub:e.symm '' K⊆W:=by rintro _ ⟨z,h,rfl⟩;exact (inside h).2.2
  refine ⟨e,W,f,K,ee,qe,qw,wo,branches,fs,compact,fun x h=>Ue (inside h).1,off,pos,hit,unit,sub,signed_room_scalar_vanishes_off_its_own_marked_test _ _ _ _ _ off,?_,?_,actual⟩
  · exact (normalize f K fs compact (fun _ h=>(inside h).1) off).trans unit
  · apply disjoint_left.mpr
    rintro _ ⟨p,no,rfl⟩ armed
    obtain ⟨i,h, _⟩:=actual p (sub armed)
    exact no i h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_R20_degree_one_test_with_all_its_recorded_disjoint_inverse_branch_windows_has_its_own_smooth_receiving_projection_and_four_dimensional_orientation_everywhere_on_its_real_target
