import C30RTod5TheSameTrueFiniteOldNormalAndItsSignedWholeLocalRoofDirectlyPayTheNativeJacobiTraceInEveryOriginalAngularOpening

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- An exact positive physical graph event already certifies the
smoothness of its own orbit reader. The original product inverse
is read on that identical event, so one does not assume an
additional differentiable change of angular labels at the finite end. -/
theorem c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(u:Q→ℝ)(X:E→M)(w:V→ℝ)(q:V→Q)
    (U:Set V)(Uo:IsOpen U)(x:V)(hx:x∈U)(wS:ContDiffOn ℝ ∞ w U):
    letI : ChartedSpace V Q := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
    let j:=actualGraphTiltedRepackImmersion w
    ContMDiffAt NativeSpaceTimeModel STModel ∞ X (j x)→
    (∀z∈U,X (j z)=(N.product (u (q z),q z)).val)→
    ContMDiffAt CutModel CutModel ∞ q x:=by
  classical
  letI : ChartedSpace V Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro j XS read
  let X₀:=X∘j
  let Y:V→H.actualOutsideOpen:=fun z=>if hz:X₀ z∈H.outside then ⟨X₀ z,hz⟩ else N.product (u (q x),q x)
  let Y₀:=fun z:V=>(Y z).val
  have d:∀z∈U,X₀ z∈H.outside:=by
    intro z hz
    rw [show X₀ z=(N.product (u (q z),q z)).val from read z hz]
    exact (N.product (u (q z),q z)).property
  have YX:EqOn Y₀ X₀ U:=fun z hz=>by simp only [Y₀,Y,dif_pos (d z hz)]
  have jC:ContDiffOn ℝ ∞ j U:=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (wS.prodMk contDiffOn_id)
  have jm:ContMDiffAt CutModel NativeSpaceTimeModel ∞ j x:=
    contMDiffAt_iff_contDiffAt.mpr (jC.contDiffAt (Uo.mem_nhds hx))
  have YS:ContMDiffAt CutModel STModel ∞ Y x:=
    (ContMDiffAt.subtypeVal_comp_iff (I:=CutModel) (I':=STModel) H.actualOutsideOpen Y x).mp
      ((XS.comp x jm).congr_of_eventuallyEq ((Uo.eventually_mem hx).mono (fun z hz=>YX hz)))
  let q₀:=Prod.snd∘N.product.symm∘Y
  have surv:ContMDiffAt CutModel CutModel ∞ q₀ x:=by
    have H₀:=N.productInverseSmooth.contMDiffAt.comp x YS
    exact contMDiff_snd.contMDiffAt.comp x H₀
  have qe:q=ᶠ[𝓝 x]q₀:=(Uo.eventually_mem hx).mono (fun z hz=>by
    have p:Y z=N.product (u (q z),q z):=Subtype.ext ((YX hz).trans (read z hz))
    change q z=(N.product.symm (Y z)).2
    rw [p,N.product.symm_apply_apply])
  exact surv.congr_of_eventuallyEq qe

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
