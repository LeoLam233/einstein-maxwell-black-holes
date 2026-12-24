import TOD2_NORM_ORIGINAL_END_K_R3
import TOD2_ANY_END_KID_01_R2

import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD2_NORM_GAUSS_METRIC

/-! The original second fundamental form is read in its defining
center chart and in any fixed common chart, with no new field K.
A true affine curve on the original end has one physical ambient
acceleration, which is carried to the second chart before polarizing. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 3950000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace OriginalKIDEndContext
variable (H : OriginalKIDEndContext (M:=M) (S:=S))

def normOriginalEndNormalWritten (p : M) (x : SpaceModel) : SpaceTimeModel :=
  chartForward p (H.selectedEnd.ι x) (H.selectedEnd.normal x)

theorem norm_same_end_diagonal_second_transition (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (U : SpaceModel) :
    immersionSecond (coordTensor H.raw.g p) (H.endMap p) x U U=
      chartForward p (H.selectedEnd.ι x)
        (immersionSecond (coordTensor H.raw.g (H.selectedEnd.ι x)) (H.endMap (H.selectedEnd.ι x)) x U U) := by
  let y := H.selectedEnd.ι x
  let c : ℝ→M := fun t=>H.selectedEnd.ι (x+t • U)
  have hzero : c 0=y := by simp [c,y]
  have m₀ : y∈(extChartAt STModel y).source := mem_extChartAt_source y
  have ho : IsOpen {z:SpaceModel|H.selectedEnd.R₀<‖z‖} := isOpen_lt continuous_const continuous_norm
  have ci : ContinuousAt H.selectedEnd.ι x :=
    (H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))).continuousAt
  have ca : ContinuousAt (fun t:ℝ=>x+t • U) 0 := continuous_const.continuousAt.add
    (continuous_id.continuousAt.smul continuous_const.continuousAt)
  have cc : ContinuousAt c 0 := ci.comp_of_eq ca (by simp)
  let j₀ := H.endMap y
  let j₁ := H.endMap p
  have j (q : M) (hq : y∈(extChartAt STModel q).source) :
      ActualJet2 (extChartAt STModel q ∘ c) 0
        (fderiv ℝ (H.endMap q) x U) (fderiv ℝ (fderiv ℝ (H.endMap q)) x U U) := by
    have A := ActualJet2.affine x U (0:ℝ)
    have B := H.endMap_smooth q hx hq
    have B' : ContDiffAt ℝ (1+1) (H.endMap q) ((fun s:ℝ=>x+s • U) 0) := by simpa using B
    simpa [Function.comp_def,c] using A.comp B'
  have J₀ : jetAcceleration (coordTensor H.raw.g y) (extChartAt STModel y y)
      (fderiv ℝ j₀ x U) (fderiv ℝ (fderiv ℝ j₀) x U U)=
      immersionSecond (coordTensor H.raw.g y) j₀ x U U := by
    change jetAcceleration (coordTensor H.raw.g y) (j₀ x) _ _=_
    simpa only [map_zero,add_zero,←immersionSecond_diagonal] using
      (jetAcceleration_comp (G:=coordTensor H.raw.g y) j₀ x U (0:SpaceModel))
  have phys := H.raw.physicalJet_of_center hzero cc (j y m₀) J₀
  obtain ⟨a,v₂,read⟩ := phys.read p hp
  have jet := j p hp
  have v := v₂.first.unique jet.first
  have a₀ := v₂.second.unique jet.second
  rw [a₀,v] at read
  have J₁ : jetAcceleration (coordTensor H.raw.g p) (extChartAt STModel p y)
      (fderiv ℝ j₁ x U) (fderiv ℝ (fderiv ℝ j₁) x U U)=
      immersionSecond (coordTensor H.raw.g p) j₁ x U U := by
    change jetAcceleration (coordTensor H.raw.g p) (j₁ x) _ _=_
    simpa only [map_zero,add_zero,←immersionSecond_diagonal] using
      (jetAcceleration_comp (G:=coordTensor H.raw.g p) j₁ x U (0:SpaceModel))
  exact J₁.symm.trans read

theorem norm_original_end_second_form_same_chart (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (i k : Ix3) :
    H.endSecond x i k =
      -chartB (coordTensor H.raw.g p) (H.endMap p x) (H.normOriginalEndNormalWritten p x)
        (immersionSecond (coordTensor H.raw.g p) (H.endMap p) x (endUnitAxis i) (endUnitAxis k)) := by
  let y := H.selectedEnd.ι x
  let N := H.selectedEnd.normal x
  let B₀ := chartB (coordTensor H.raw.g y) (H.endMap y x)
  let B₁ := chartB (coordTensor H.raw.g p) (H.endMap p x)
  let Q₀ := immersionSecond (coordTensor H.raw.g y) (H.endMap y) x
  let Q₁ := immersionSecond (coordTensor H.raw.g p) (H.endMap p) x
  let n := H.normOriginalEndNormalWritten p x
  let b (U V : SpaceModel) := B₀ N (Q₀ U V)
  let c (U V : SpaceModel) := B₁ n (Q₁ U V)
  have hcenter : y∈(extChartAt STModel y).source := mem_extChartAt_source y
  have a₀ := (extChartAt STModel y).map_source hcenter
  have a₁ := (extChartAt STModel p).map_source hp
  have hd (U : SpaceModel) : c U U=b U U := by
    change B₁ n (Q₁ U U)=B₀ N (Q₀ U U)
    rw [H.norm_same_end_diagonal_second_transition p hx hp U]
    exact (H.raw.chartPair p hp N (Q₀ U U)).trans (H.raw.center_metric y N (Q₀ U U)).symm
  have S₀ (U V : SpaceModel) : Q₀ U V=Q₀ V U :=
    norm_cut_real_ambient_second_symm _ (H.endMap y) x U V
      (actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz y _ a₀) (H.endMap_smooth y hx hcenter)
  have S₁ (U V : SpaceModel) : Q₁ U V=Q₁ V U :=
    norm_cut_real_ambient_second_symm _ (H.endMap p) x U V
      (actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p _ a₁) (H.endMap_smooth p hx hp)
  have P (U V : SpaceModel) : c U V=b U V := by
    have h := hd (U+V)
    unfold c b at h
    simp only [map_add,add_apply,S₀ V U,S₁ V U] at h
    change B₁ n (Q₁ U V)=B₀ N (Q₀ U V)
    have hU := hd U
    have hV := hd V
    unfold b c at hU hV
    linarith only [h,hU,hV]
  change secondCoord (coordTensor H.raw.g y) (H.endMap y)
    (fun _=>chartForward y y N) x i k= -(c (endUnitAxis i) (endUnitAxis k))
  rw [P]
  have Q := secondCoord_eq (j:=H.endMap y) (x:=x) (H.endMap_smooth y hx hcenter)
      (coordTensor H.raw.g y) (fun _=>chartForward y y N) i k
  rw [ClassificationInput.center_forward] at Q ⊢
  exact Q

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_same_end_diagonal_second_transition
#print axioms EMClassification.OriginalKIDEndContext.norm_original_end_second_form_same_chart

