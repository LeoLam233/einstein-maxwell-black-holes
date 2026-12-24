import C30RSeatEndsTheSameOriginalSignedDegreeKeepsItsOneActualCoorientedPhysicalAtlasAndPositiveFourFrameAtEveryOriginalStationaryClockOfEveryReceivingChartR2
import C30RSeatEndsOneActualOldSectionEventDeterminesTheHandednessOfItsFrozenPhysicalStationaryProjectionIntoTheSameSignedDegreeRoomR4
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
theorem the_actual_degree_one_integral_and_the_positive_reference_sign_at_each_registered_material_event_use_one_and_the_same_original_section_and_recipient_atlas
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
  obtain ⟨B,A,ε,E,sq,_,_,_,sign,⟨o,s,P,ss,si,_,flip,_,sm,vol,owned,flow,coor,rank,_,_⟩,cover,_,degree⟩:=
    R.the_same_signed_degree_one_on_the_true_original_section_retains_the_full_smooth_stationary_product_and_the_actual_cooriented_source_and_receiving_four_frames_at_all_reference_events
  refine ⟨B,A,E,cover,degree,sign,?_⟩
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
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degree_one_integral_and_the_positive_reference_sign_at_each_registered_material_event_use_one_and_the_same_original_section_and_recipient_atlas
