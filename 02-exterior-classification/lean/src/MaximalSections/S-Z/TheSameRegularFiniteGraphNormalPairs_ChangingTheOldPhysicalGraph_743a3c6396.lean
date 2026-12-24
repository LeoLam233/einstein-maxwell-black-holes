import C30RTod5TheSameTrueOldRegularPositiveHalfGraphPaysTheFullNativeWeakMaximalLawDirectlyFromTheAlreadySolvedPhysicalSection
import C30RTod5TheActualOriginalStationarySectionPaysTheSpacelikeMeridianSquareInItsOwnRealRegularFiniteWriterR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M Z:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace Z][ChartedSpace V Z][IsManifold CutModel ∞ Z]

/-- A regular wall graph is not a second spacelike surface. Its own
coordinate unit conormal transfers to the identical original old
section and is perpendicular to every original section tangent,
not just to a specially chosen three-frame. -/
theorem c30rTod5_the_true_regular_finite_graphs_unit_normal_is_a_unit_normal_to_all_tangents_of_the_same_uncut_original_section
    (g:MetricField M)(X:E→M)(σ:Z→M)(q:V→Z)(h:V→ℝ)(p:V)(B:Cov2)(n:E)
    (hs:DifferentiableAt ℝ h p)
    (qs:MDifferentiableAt CutModel CutModel q p)
    (ss:MDifferentiableAt CutModel STModel σ (q p)):
    let j:=actualGraphTiltedRepackImmersion h
    let DX:=mfderiv NativeSpaceTimeModel STModel X (j p)
    MDifferentiableAt NativeSpaceTimeModel STModel X (j p)→Function.Injective DX→
    X∘j=ᶠ[𝓝 p]σ∘q→
    B (j p)=restMassActualNativeSpacetimeTensorPull X g (j p)→
    chartB B (j p) n n= -1 →
    (∀v:V,chartB B (j p) n (fderiv ℝ j p v)=0)→
    let ν:E:=DX n
    g (σ (q p)) ν ν= -1 ∧
    ∀v:TangentSpace CutModel (q p),g (σ (q p)) ν (mfderiv CutModel STModel σ (q p) v)=0:=by
  intro j DX xs Xi same raw one ort ν
  have Djs:DifferentiableAt ℝ j p:=
    actualAxisRepack.symm.differentiableAt.comp p (hs.prodMk differentiableAt_id)
  have Dj:HasMFDerivAt CutModel NativeSpaceTimeModel j p (fderiv ℝ j p):=
    Djs.hasFDerivAt.hasMFDerivAt
  let A:=fderiv ℝ j p
  let C:=mfderiv CutModel CutModel q p
  let D:=mfderiv CutModel STModel σ (q p)
  have eq:DX.comp A=D.comp C:=
    ((xs.hasMFDerivAt.comp p Dj).congr_of_eventuallyEq same.symm).mfderiv.symm.trans
      (ss.hasMFDerivAt.comp p qs.hasMFDerivAt).mfderiv
  have d(v:V):DX (A v)=D (C v):=congrArg (fun f:V→L[ℝ]E=>f v) eq
  have a(v:V):actualAxisRepack (A v)=(fderiv ℝ h p v,v):=by
    rw [actualGraph_same_tilted_repack_immersion_true_differential h p v hs,
      actualAxisRepack.apply_symm_apply]
  have Ai:Function.Injective A:=by
    intro v v' ve
    have s:=congrArg actualAxisRepack ve
    rw [a,a] at s
    exact congrArg Prod.snd s
  have Ci:Function.Injective C:=by
    intro v v' ve
    apply Ai
    apply Xi
    exact (d v).trans ((congrArg D ve).trans (d v').symm)
  have Cs:Function.Surjective C:=(LinearMap.injective_iff_surjective (f:=C.toLinearMap)).mp Ci
  have point:X (j p)=σ (q p):=same.self_of_nhds
  have pair(a b:E):chartB B (j p) a b=g (σ (q p)) (DX a) (DX b):=by
    calc
      _=chartB (restMassActualNativeSpacetimeTensorPull X g) (j p) a b:=by simp only [chartB_eval,raw]
      _=g (X (j p)) (DX a) (DX b):=
        c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent X g (j p) a b
      _=_:=by rw [point]
  refine ⟨(pair n n).symm.trans one,?_⟩
  intro v
  obtain ⟨w,hw⟩:=Cs v
  have o:g (σ (q p)) ν (DX (A w))=0:=(pair n (A w)).symm.trans (ort w)
  have ex:DX (A w)=D v:=(d w).trans (congrArg D hw)
  exact (congrArg (fun h:E=>g (σ (q p)) ν h) ex).symm.trans o

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_regular_finite_graphs_unit_normal_is_a_unit_normal_to_all_tangents_of_the_same_uncut_original_section
