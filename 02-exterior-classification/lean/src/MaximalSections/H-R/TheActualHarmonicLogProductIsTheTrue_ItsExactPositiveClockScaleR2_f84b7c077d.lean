import C30RTod5TheActualFarLogarithmicComparisonBoxIsARealSmoothSpatialRechartOfTheSameOriginalCartesianCoordinatesR2
import C30RTod5TheVerySameMatchedHarmonicProductWritesTheActualFarMetricAndPhysicalTimeOnItsOriginalLogRatioBufferR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The ordinary old solution's equation may be taken in the genuine
logarithmic orbit chart: its spatial inverse and rescaled positive
time give the very same original physical event. No new Euclidean
PDE or periodic angular identification is introduced. -/
theorem c30rTod5_the_same_old_logarithmic_comparison_writer_is_the_original_product_in_one_true_spatial_rechart_with_its_actual_positive_clock
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph Q V)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (q:V)(ε:ℝ)(ep:0<ε)(W:Set E)(Wo:IsOpen W)
    (Wr:∀z∈W,0<axisRead 1 z)
    (far:∀z∈W,r<‖actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)‖):
    letI := H.actualOrbitChartedSpace
    let σ:=fun x:V=>q+ε • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,x))
    let c:=N.a⁻¹*ε
    let F:=fun z:E=>actualAxisRepack.symm (0,q)+ε • c30rTod5HarmonicLogRatioShape z
    ∃e:OpenPartialHomeomorph Q V,0<c ∧
      e.source=k.source ∧ e.target={x|0<x 0 ∧ σ x∈k.target} ∧
      (∀x,e.symm x=k.symm (σ x)) ∧
      ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀z∈W,restActualGraphProjection z∈e.target ∧
        restMassActualProductChartRead N.product e c z=restMassActualProductChartRead N.product k N.a⁻¹ (F z) :=by
  letI := H.actualOrbitChartedSpace
  intro σ c F
  have event:=(c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
    N k eAF r AF T Tread q ε ep W Wo Wr far).2
  obtain ⟨A,AU,AV,Aread,_,As,Ai⟩:=
    c30rTod5_the_literal_far_logarithmic_reception_is_a_true_open_spatial_rechart_with_its_smooth_inverse q ε ep
  obtain ⟨R,Rr,RP,RD,kt,ks,kS,ki,cut⟩:=AF
  let e:=k.trans A.symm
  have es:e.source=k.source:=by
    simp [e,OpenPartialHomeomorph.trans_source,AV]
  have et:e.target={x|0<x 0 ∧ σ x∈k.target}:=by
    rw [show e.target=(k.trans A.symm).target from rfl,OpenPartialHomeomorph.trans_target]
    ext x
    change (x∈A.source ∧ A x∈k.target) ↔ _
    rw [AU,Aread x]
    rfl
  have ei(x:V):e.symm x=k.symm (σ x):=by
    change k.symm (A x)=_
    rw [Aread x]
  have bothC:ContMDiffOn CutModel CutModel ∞ e e.source:=by
    rw [es]
    exact Ai.contMDiff.comp_contMDiffOn kS
  have bothI:ContMDiffOn CutModel CutModel ∞ e.symm e.target:=by
    change ContMDiffOn CutModel CutModel ∞ (k.symm∘A) e.target
    have sub:e.target⊆A.source:=by
      intro x hx
      rw [AU]
      rw [et] at hx
      exact hx.1
    exact ki.comp (As.contMDiffOn.mono sub) (fun x hx=>by
      change A x∈k.target
      rw [Aread x]
      rw [et] at hx
      exact hx.2)
  refine ⟨e,mul_pos (inv_pos.mpr N.a0) ep,es,et,ei,bothC,bothI,?_⟩
  intro z Z
  have read:=event z Z
  let w:=restActualGraphProjection z
  have qeq:σ w=actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z):=rfl
  have hwt:w∈e.target:=by
    rw [et]
    change 0<axisRead 1 z ∧ σ w∈k.target
    exact ⟨Wr z Z,qeq.symm ▸ read.1⟩
  refine ⟨hwt,?_⟩
  apply N.product.symm.injective
  change N.product.symm (N.product (c*axisRead 0 z,e.symm w))=
    N.product.symm (restMassActualProductChartRead N.product k N.a⁻¹ (F z))
  rw [N.product.symm_apply_apply,read.2.1,ei w,qeq]
  congr 1
  exact mul_assoc _ _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_logarithmic_comparison_writer_is_the_original_product_in_one_true_spatial_rechart_with_its_actual_positive_clock
