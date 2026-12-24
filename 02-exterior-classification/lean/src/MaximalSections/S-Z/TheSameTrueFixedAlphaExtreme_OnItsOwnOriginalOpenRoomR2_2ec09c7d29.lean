import C30RTod5TheSameTrueOldRegularPositiveHalfGraphPaysTheFullNativeWeakMaximalLawDirectlyFromTheAlreadySolvedPhysicalSection
import C30RTod5TheSameTrueFixedAlphaExtremeHeightIsSmoothInItsOriginalNativeWindowAndRegistersTheActualUncutGraphEventThroughoutThatWindowR4
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- In its actual open native receiving room, the measured
fixed-alpha extreme roof is exactly the original old maximal
section. Its own physical smooth original pull and real immersion
therefore pay both the nonstationary geometric gauge and its complete
weak family with the original time source. -/
theorem c30rTod5_the_same_actual_physical_extreme_open_graph_reads_its_original_maximal_gauge_and_weak_equation_without_a_second_local_solution
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(X:E→M)(x₀:H.actualOutsideOpen)(h:V→ℝ)
    (U:Opens V)(W:Opens E):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let j:=actualGraphTiltedRepackImmersion h
    let G:=restMassActualNativeSpacetimeTensorPull X H.g
    let p:=actualGraphVerticalPhysicalSlope h
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    ContMDiffOn NativeSpaceTimeModel STModel ∞ X W→(∀z∈W,X z∈H.outside)→
    ContDiffOn ℝ ∞ h U→MapsTo j U W→
    (∀x∈U,∃q:Q,X (j x)=(N.product (u q,q)).val)→
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).det<0)→(∀z∈W,(G z).transpose=G z)→
    (∀z∈W,∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))→
    (∀x∈U,chartB G (j x) (eAxis 0) (eAxis 0)<0)→
    ContDiffOn ℝ ∞ n U ∧
    (∀x∈U,0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
      (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧ actualGraphImmersionMaximalGauge G j n x=0 ∧
      chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0) ∧
    (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆U→
      (∫ x,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay h y))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay h) φ x)=0):=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro j G p n us law xs enter hs jw hits gs gd gy lor tt
  let Y:E→H.actualOutsideOpen:=fun z=>if hz:X z∈H.outside then ⟨X z,hz⟩ else x₀
  let Y₀:=fun z:E=>(Y z).val
  have same:EqOn Y₀ X W:=fun z hz=>by simp only [Y₀,Y,dif_pos (enter z hz)]
  have YS:ContMDiffOn NativeSpaceTimeModel STModel ∞ Y W:=by
    intro z hz
    have Yeq:Y₀=ᶠ[𝓝 z]X:=(W.isOpen.eventually_mem hz).mono (fun q hq=>same hq)
    have zs:=((xs.contMDiffAt (W.isOpen.mem_nhds hz)).congr_of_eventuallyEq Yeq)
    exact ((ContMDiffAt.subtypeVal_comp_iff (I:=NativeSpaceTimeModel) (I':=STModel)
      H.actualOutsideOpen Y z).mp zs).contMDiffWithinAt
  have raw:EqOn G (restMassActualNativeSpacetimeTensorPull Y₀ H.g) W:=by
    intro z hz
    have d:Y₀=ᶠ[𝓝 z]X:=(W.isOpen.eventually_mem hz).mono (fun q hq=>same hq)
    have E':=((xs.contMDiffAt (W.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
    have eqD:=(E'.congr_of_eventuallyEq d).mfderiv
    ext i k
    change H.g (X z) (mfderiv NativeSpaceTimeModel STModel X z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel X z (eAxis k))=
      H.g (Y₀ z) (mfderiv NativeSpaceTimeModel STModel Y₀ z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel Y₀ z (eAxis k))
    rw [eqD,same hz]
    simp [tangentSpaceCast]
  have seen(x:V)(hx:x∈U):∃q:Q,Y (j x)=N.product (u q,q):=by
    obtain ⟨q,qread⟩:=hits x hx
    exact ⟨q,Subtype.ext ((same (jw hx)).trans qread)⟩
  have pos(x:V)(hx:x∈U)(a:E)(ha:chartB G (j x) a a<0)(v:E)(ha₀:chartB G (j x) a v=0)(vn:v≠0):
      0<chartB G (j x) v v:=by
    obtain ⟨I,eq⟩:=lor (j x) (jw hx)
    by_contra! no
    have sym:chartB G (j x) v a=chartB G (j x) a v:=
      c30rLead14_written_symm_of_same_matrix G (j x) v a
        (fun i k=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i k) (gy (j x) (jw hx))).symm)
    have nz:I v≠0:=fun h=>vn (I.injective (h.trans I.map_zero.symm))
    have res:=c30rLead14_minkowski_causal_perp_written (I v) (I a) nz (eq v v ▸ no)
      (eq v a ▸ sym.trans ha₀)
    rw [←eq a a] at res
    exact ha.not_ge res
  obtain ⟨ns,paid,weak⟩:=
    c30rTod5_the_same_old_uncut_maximal_section_satisfies_the_true_half_weak_equation_in_its_registered_regular_writer
      N Qe u Y G h U W us law YS hs jw seen raw gs gd gy lor pos tt
  refine ⟨ns,fun x hx=>?_,weak⟩
  obtain ⟨pr,one,orth,gauge⟩:=paid x hx
  have hD:DifferentiableAt ℝ h x:=(hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have f:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
    G h x hD (gy _ (jw hx)) (isUnit_iff_ne_zero.mpr (gd _ (jw hx)).ne) pr
  exact ⟨pr,one,orth,gauge,tt x hx,f.2.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_physical_extreme_open_graph_reads_its_original_maximal_gauge_and_weak_equation_without_a_second_local_solution
