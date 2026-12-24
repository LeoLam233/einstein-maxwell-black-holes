import C30RSeatEndsTheSameR20StokesCertificateAndItsActualFourDimensionalGeometricMaterialRoomsProduceTheUniqueOriginalReferencePointWithoutAnyLocalIntegralEqualitiesR3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem translating_the_material_clock_changes_only_the_time_reading
    (y:SpaceModel)(a s:ℝ):
    restTimeWrittenSlice a y + s • eAxis 0 = restTimeWrittenSlice (a+s) y:=by
  unfold restTimeWrittenSlice
  rw [add_smul];abel

/-- At a positive physical material point the height on the old section
need not be zero, bounded on the whole end, or constant on the screen.
Translate the true four-dimensional chart by the actual *value* at this
point.  The new graph still has the full derivative of the varying old
height.  Its frozen reference is taken at that same fixed old time, not
on a nearby choice of cut.  The old stationary orbit identifies this
reference with the zero-time angularly transported one. -/
theorem freezing_the_actual_material_height_in_its_own_positive_room_pays_the_entire_R20_four_frame_without_identifying_the_source_and_the_distant_frozen_angle_charts
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (B₀:ActualSpatialMetricAtlas R.sectionSet)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (c:OpenPartialHomeomorph R.sectionSet SpaceModel)(x:SpaceModel)(xc:x∈c.target)
    (J:SpaceTimeModel→H.actualOutsideOpen)(h:SpaceModel→ℝ)(ξ:ℝ)(u:ℝ→SpaceModel)
    (F:ℝ×SpaceModel→SpaceModel):
    let ι:=fun p:R.sectionSet=>p.val.val
    let χ:=c.symm
    let j₀:=fun w:SpaceTimeModel=>(J w).val
    let ζ₀:=restTimeWrittenSlice (h x) x
    ContDiffAt ℝ ∞ h x →
    ContMDiffAt NativeSpaceTimeModel STModel ∞ J ζ₀ →
    Injective (mfderiv NativeSpaceTimeModel STModel j₀ ζ₀) →
    DifferentiableAt ℝ ((B₀.chart (χ x))∘χ) x →
    (ι∘χ)=ᶠ[𝓝 x] (fun y=>j₀ (restTimeWrittenSlice (h y) y)) →
    H.actualOrbitProjection (J ζ₀)∈e.source →
    u 0=x → DifferentiableAt ℝ u 0 →
    ((fun t:ℝ=>H.flow.eval t (j₀ ζ₀))=ᶠ[𝓝 0]
      fun t=>j₀ (restTimeWrittenSlice (ξ*t+h x) (u t))) →
    ((∃d:M→ℝ, MDifferentiableAt STModel RModel d (ι (χ x)) ∧
       (0:ℝ)<(mfderiv STModel RModel d (ι (χ x)) (H.timeDirection (ι (χ x))) : ℝ) ∧
         0<ξ*fderiv ℝ (d∘j₀) ζ₀ (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
       FutureCausal H.g H.timeDirection (j₀ ζ₀)
         (ξ • mfderiv NativeSpaceTimeModel STModel j₀ ζ₀ (eAxis 0))) →
    (∀ᶠ y in 𝓝 x,∃p:H.actualOutsideOpen,F (-h x,y)=e (H.actualOrbitProjection p) ∧
         H.flow.eval (ξ*h x) p.val=j₀ (restTimeWrittenSlice (h x) y)) →
    ∃(j:SpaceTimeModel→M)(ref:SpaceModel→H.actualOutsideOpen)(hh:SpaceModel→ℝ)
      (ζ:ℝ)(U:ℝ→SpaceModel),let z:=restTimeWrittenSlice 0 x
      hh x=0 ∧ DifferentiableAt ℝ hh x ∧ ContinuousAt χ x ∧
      DifferentiableAt ℝ ((B₀.chart (χ x))∘χ) x ∧
      ContMDiffAt NativeSpaceTimeModel STModel ∞ j z ∧ Injective (mfderiv NativeSpaceTimeModel STModel j z) ∧
      ContMDiffAt NativeSpaceModel STModel ∞ ref x ∧ H.actualOrbitProjection (ref x)∈e.source ∧
      ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (hh y) y)) ∧
      ((fun y=>(ref y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y)) ∧
      U 0=x ∧ DifferentiableAt ℝ U 0 ∧
      ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (U t))) ∧
      ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x ∧
      ((∃d:M→ℝ, MDifferentiableAt STModel RModel d (ι (χ x)) ∧
        (0:ℝ)<(mfderiv STModel RModel d (ι (χ x)) (H.timeDirection (ι (χ x))) : ℝ) ∧
        0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
      FutureCausal H.g H.timeDirection (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))) ∧
      ((fun y:SpaceModel=>F (-h x,y))=ᶠ[𝓝 x] fun y=>e (H.actualOrbitProjection (ref y))):=by
  intro ι χ j₀ ζ₀ hs js rank written graph inside u₀ us action orientation frozen
  let z:=restTimeWrittenSlice 0 x
  let k:=fun w:SpaceTimeModel=>w+(h x) • eAxis 0
  let j:=j₀∘k
  let hh:=fun y:SpaceModel=>h y-h x
  let ref:=fun y:SpaceModel=>J (restTimeWrittenSlice (h x) y)
  have clock (a:ℝ)(y:SpaceModel):k (restTimeWrittenSlice a y)=restTimeWrittenSlice (a+h x) y:=
    translating_the_material_clock_changes_only_the_time_reading y a (h x)
  have base:k z=ζ₀:=by rw [show k z=restTimeWrittenSlice (0+h x) x from clock 0 x,zero_add]
  have kj:HasFDerivAt k (ContinuousLinearMap.id ℝ SpaceTimeModel) z:=(hasFDerivAt_id z).add_const _
  have kc:ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ k z:=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
  have jp:ContMDiffAt NativeSpaceTimeModel STModel ∞ j₀ ζ₀:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp ζ₀ js
  have jp':ContMDiffAt NativeSpaceTimeModel STModel ∞ j₀ (k z):=base.symm ▸ jp
  have atj:ContMDiffAt NativeSpaceTimeModel STModel ∞ j z:=jp'.comp z kc
  have dk:mfderiv NativeSpaceTimeModel NativeSpaceTimeModel k z=ContinuousLinearMap.id ℝ SpaceTimeModel:=
    (mfderiv_eq_fderiv (f:=k) (x:=z)).trans kj.fderiv
  have dj:mfderiv NativeSpaceTimeModel STModel j z=mfderiv NativeSpaceTimeModel STModel j₀ ζ₀:=by
    change mfderiv NativeSpaceTimeModel STModel (j₀∘k) z=_
    rw [mfderiv_comp z (jp'.mdifferentiableAt (by simp)) (kc.mdifferentiableAt (by simp)),dk]
    ext v
    change (mfderiv NativeSpaceTimeModel STModel j₀ (k z)) v=(mfderiv NativeSpaceTimeModel STModel j₀ ζ₀) v
    rw [base]
  have atp:j z=j₀ ζ₀:=congrArg j₀ base
  have fix:ContMDiffAt NativeSpaceModel NativeSpaceTimeModel ∞ (restTimeWrittenSlice (h x)) x:=by
    apply contMDiffAt_iff_contDiffAt.mpr
    change ContDiffAt ℝ ∞ (fun y:SpaceModel=>(h x) • eAxis 0 + restSpatialToSpaceTime y) x
    exact contDiffAt_const.add restSpatialToSpaceTime.contDiff.contDiffAt
  have gs:ContMDiffAt NativeSpaceModel NativeSpaceTimeModel ∞ (fun y:SpaceModel=>restTimeWrittenSlice (h y) y) x:=by
    apply contMDiffAt_iff_contDiffAt.mpr
    exact (hs.smul contDiffAt_const).add restSpatialToSpaceTime.contDiff.contDiffAt
  have old0 : ContMDiffAt NativeSpaceModel STModel ∞
      (j₀ ∘ fun y : SpaceModel => restTimeWrittenSlice (h y) y) x := by
    exact ContMDiffAt.comp x jp gs
  have old : ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x :=
    old0.congr_of_eventuallyEq graph
  refine ⟨j,ref,hh,ξ,u,sub_self _,(hs.differentiableAt (by simp)).sub_const _,
    c.symm.continuousAt xc,written,atj,dj.symm ▸ rank,js.comp x fix,inside,?_,?_,u₀,us,?_,old,?_,?_⟩
  · filter_upwards [graph] with y g
    change ι (χ y)=j₀ (k (restTimeWrittenSlice (h y-h x) y))
    rwa [clock,sub_add_cancel]
  · exact Eventually.of_forall (fun y=>by
      change j₀ (restTimeWrittenSlice (h x) y)=j₀ (k (restTimeWrittenSlice 0 y))
      rw [clock,zero_add])
  · filter_upwards [action] with t ht
    change H.flow.eval t (j z)=j₀ (k (restTimeWrittenSlice (ξ*t) (u t)))
    rwa [atp,clock]
  · rcases orientation with ⟨d,ds,do₀,price,level⟩|causal
    · refine Or.inl ⟨d,ds,do₀,?_,level⟩
      have de:MDifferentiableAt STModel RModel d (j₀ ζ₀):=graph.eq_of_nhds ▸ ds
      have dp:DifferentiableAt ℝ (d∘j₀) ζ₀:=
        mdifferentiableAt_iff_differentiableAt.mp (de.comp ζ₀ (jp.mdifferentiableAt (by simp)))
      have dpk:HasFDerivAt (d∘j₀) (fderiv ℝ (d∘j₀) ζ₀) (k z):=base.symm ▸ dp.hasFDerivAt
      have eq:fderiv ℝ (d∘j) z=fderiv ℝ (d∘j₀) ζ₀:=by
        change fderiv ℝ ((d∘j₀)∘k) z = fderiv ℝ (d∘j₀) ζ₀
        simpa only [ContinuousLinearMap.comp_id] using (dpk.comp z kj).fderiv
      rwa [eq]
    · right; rwa [dj,atp]
  · filter_upwards [frozen] with y hy
    obtain ⟨p,f,m⟩:=hy
    have q:H.actualOrbitProjection p=H.actualOrbitProjection (ref y):=Quotient.sound ⟨ξ*(h x),m⟩
    exact f.trans (congrArg e q)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.freezing_the_actual_material_height_in_its_own_positive_room_pays_the_entire_R20_four_frame_without_identifying_the_source_and_the_distant_frozen_angle_charts
