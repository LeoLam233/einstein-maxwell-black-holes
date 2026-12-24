import TOD2_NORM_ACTUAL_CUT_SHAPE_R2
import TOD2_ANY_END_KID_02_R3

import TOD2_NORM_ORIGINAL_END_K_R3
import TOD2_NORM_INTRINSIC_SPLIT_R3

/-! Original induced metric and second form in one common
fixed chart, with the supplied physical unit normal. -/
namespace EMClassification
open Set Function Filter
open scoped Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4550
set_option maxHeartbeats 4300000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace OriginalKIDEndContext
variable (H : OriginalKIDEndContext (M:=M) (S:=S))

theorem norm_actual_original_endMap_contDiffAt_top (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.endMap p) x := by
  have ho : IsOpen {y:SpaceModel|H.selectedEnd.R₀<‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (H.selectedEnd.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  exact (he.comp x hi).contDiffAt

theorem norm_actual_original_endMetric_contDiffAt_top (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (i k : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>H.endMetric y i k) x := by
  let G := coordTensor H.raw.g p
  let J := H.endMap p
  have hj := H.norm_actual_original_endMap_contDiffAt_top p hx hp
  have hJ := hj.fderiv_right (m:=∞) (by simp)
  have Z : J x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have hb := (actualChartB_smooth H.raw.g H.raw.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds Z)
  have B : ContDiffAt ℝ ∞ (fun y=>chartB G (J y)) x := hb.comp x hj
  have d : ContDiffAt ℝ ∞ (fun y=>immersionMetric G J y (endUnitAxis i) (endUnitAxis k)) x :=
    (B.clm_apply (hJ.clm_apply contDiffAt_const)).clm_apply (hJ.clm_apply contDiffAt_const)
  exact d.congr_of_eventuallyEq ((H.endMetric_germ p hx hp).mono (fun _ e=>e i k))

theorem norm_same_written_end_normal_unit_and_ortho (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) :
    let G := coordTensor H.raw.g p
    let j := H.endMap p
    let n := H.normOriginalEndNormalWritten p x
    chartB G (j x) n n= -1 ∧ ∀U,chartB G (j x) n (fderiv ℝ j x U)=0 := by
  let y := H.selectedEnd.ι x
  let n := H.selectedEnd.normal x
  have A := H.selectedEnd.normal_actual x (H.beyond_original_radius.trans hx)
  have ht := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show y∈(chartAt SpaceTimeModel p).source by simpa only [extChartAt_source] using hp)
  have v (U : SpaceModel) : fderiv ℝ (H.endMap p) x U=
      chartForward p y (mfderiv CutModel STModel H.selectedEnd.ι x U) := by
    change fderiv ℝ ((extChartAt STModel p)∘H.selectedEnd.ι) x U=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp x ht (H.tailCut_diff hx)]
    rfl
  refine ⟨(H.raw.chartPair p hp n n).trans A.1,?_⟩
  intro U
  rw [v]
  exact (H.raw.chartPair p hp n (mfderiv CutModel STModel H.selectedEnd.ι x U)).trans (A.2.2 U)

theorem norm_true_initial_cut_shape_on_germ (p : M) {x : SpaceModel}
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source)
    (hinv : ∀ᶠ y in 𝓝 x,IsUnit (H.endMetric y).det) :
    let G := coordTensor H.raw.g p
    let j := H.endMap p
    let n := H.normOriginalEndNormalWritten p
    let L := normCutIntrinsicGamma H.endMetric
    let K := fun y=>endMatrixPair (H.endSecond y)
    (∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=(fderiv ℝ j y) (L y U V)+K y U V • n y) ∧
    (∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1 ∧
      ∀U,chartB G (j y) (n y) (fderiv ℝ j y U)=0) := by
  let e := extChartAt STModel p
  let G := coordTensor H.raw.g p
  let j := H.endMap p
  let n := H.normOriginalEndNormalWritten p
  have ho : IsOpen {y:SpaceModel|H.R<‖y‖} := isOpen_lt continuous_const continuous_norm
  have ho₀ : IsOpen {y:SpaceModel|H.selectedEnd.R₀<‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho₀.mem_nhds (H.beyond_original_radius.trans hx))
  have P : ∀ᶠ y in 𝓝 x,H.selectedEnd.ι y∈e.source :=
    hi.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem hp)
  have R : ∀ᶠ y in 𝓝 x,H.R<‖y‖ := ho.eventually_mem hx
  refine ⟨?_,?_⟩
  · filter_upwards [R,P,hinv] with y hy hq hM
    intro U V
    have atgt : j y∈e.target := e.map_source hq
    have m := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p (j y) atgt
    have g := actualMetricJetAt H.raw.g H.raw.g_smooth p (j y) atgt
    have kn := H.norm_same_written_end_normal_unit_and_ortho p hy hq
    have nd (v : SpaceTimeModel) (h : ∀w,chartB G (j y) w v=0) : v=0 := by
      apply H.raw.chartNondegenerate p hq
      intro w
      change TVec (H.selectedEnd.ι y) at w
      let u := chartForward p (H.selectedEnd.ι y) w
      change chartB G (j y) u v=chartB G (j y) u 0
      exact (h u).trans (map_zero _).symm
    exact norm_cut_same_h_K_shape_split G j n H.endMetric H.endSecond y U V m g
      (H.endMap_smooth p hy hq) (H.endMetric_germ p hy hq).self_of_nhds
      (H.norm_original_end_second_form_same_chart p hy hq) (H.endMetric_derivative p hy hq) kn.1 kn.2 nd hM
  · exact (R.and P).mono (fun _ h=>H.norm_same_written_end_normal_unit_and_ortho p h.1 h.2)

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_actual_original_endMetric_contDiffAt_top
#print axioms EMClassification.OriginalKIDEndContext.norm_same_written_end_normal_unit_and_ortho
#print axioms EMClassification.OriginalKIDEndContext.norm_true_initial_cut_shape_on_germ

