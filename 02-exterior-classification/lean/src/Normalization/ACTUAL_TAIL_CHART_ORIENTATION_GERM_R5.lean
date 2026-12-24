import TOD2_NORM_ORIGINAL_TAIL_WRITTEN_TENSOR_MATRIX_R5
import TOD2_NORM_FLOWBOX_SIGNED_HODGE_GERM_R2

/-! Actual chart source and its orientation sign persist in
a real neighborhood in the exact Cartesian product. All
estimates on the two-form and twist can be transferred with
one sign even if no single ambient EChart covers the end. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2250000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_tail_jacobian_det_continuousAt
    (P : V4→V4) (z : V4) (reg : ContDiffAt ℝ 2 P z) :
    ContinuousAt (fun y=>(fluxTransferMatrix (fderiv ℝ P y)).det) z := by
  let A := fun y:V4=>fluxTransferMatrix (fderiv ℝ P y)
  have d : ContinuousAt (fun y=>fderiv ℝ P y) z :=
    (reg.fderiv_right (m:=1) (by decide)).continuousAt
  have entry (i j : Ix4) : ContinuousAt (fun y=>A y i j) z := by
    have x₀ : ContinuousAt (fun y=>fderiv ℝ P y (eAxis j)) z :=
      ContinuousAt.comp (g:=ContinuousLinearMap.apply ℝ V4 (eAxis j)) (f:=fun y=>fderiv ℝ P y)
        (ContinuousLinearMap.apply ℝ V4 (eAxis j)).continuous.continuousAt d
    have x₁ : ContinuousAt (fun y=>(fderiv ℝ P y (eAxis j)) i) z :=
      ContinuousAt.comp (g:=axisRead i) (f:=fun y=>fderiv ℝ P y (eAxis j))
        (axisRead i).continuous.continuousAt x₀
    simpa only [A,fluxTransferMatrix_apply] using x₁
  classical
  change ContinuousAt (fun y=>(A y).det) z
  simp only [Matrix.det_apply']
  have muls (σ : Equiv.Perm Ix4) (D : Finset Ix4) :
      ContinuousAt (fun y:V4=>∏i∈D,A y (σ i) i) z := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (continuousAt_const (y:=(1:ℝ)) :
        ContinuousAt (fun _ : V4=>(1:ℝ)) z)
    | @insert i D hin hD =>
      simp only [Finset.prod_insert hin]
      exact (entry (σ i) i).mul hD
  let coeff := fun (σ:Equiv.Perm Ix4) (y:V4)=>((σ.sign:ℤ):ℝ)*∏i:Ix4,A y (σ i) i
  have sums (D : Finset (Equiv.Perm Ix4)) : ContinuousAt (fun y:V4=>∑σ∈D,coeff σ y) z := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:ℝ)) :
        ContinuousAt (fun _ : V4=>(0:ℝ)) z)
    | @insert i D hin hD =>
      simp only [Finset.sum_insert hin]
      exact (continuousAt_const.mul (muls i Finset.univ)).add hD
  exact sums Finset.univ

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_tail_chart_source_germ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : V4) (R : ℝ) (hR : H.R≤R)
    (hx : R<‖(normOriginalTailFrame.symm z).2‖)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    ∀ᶠ y in 𝓝 z,R<‖(normOriginalTailFrame.symm y).2‖ ∧
      H.tailSweep (normOriginalTailFrame.symm y)∈(extChartAt STModel p).source := by
  let J := normOriginalTailFrame.symm
  let a := J z
  have xO : H.selectedEnd.R₀<‖a.2‖ := H.beyond_original_radius.trans (hR.trans_lt hx)
  have U : IsOpen {b:E|H.selectedEnd.R₀<‖b‖} := isOpen_lt continuous_const continuous_norm
  have cut : ContinuousAt H.selectedEnd.ι a.2 :=
    (H.selectedEnd.smooth.contMDiffAt (U.mem_nhds xO)).continuousAt
  have pre : ContinuousAt (fun y:V4=>H.selectedEnd.ι (J y).2) z :=
    ContinuousAt.comp (g:=H.selectedEnd.ι) (f:=fun y:V4=>(J y).2)
      cut (continuous_snd.comp J.continuous).continuousAt
  have both : ContinuousAt (fun y:V4=>((J y).1,H.selectedEnd.ι (J y).2)) z :=
    (continuous_fst.comp J.continuous).continuousAt.prodMk pre
  have event : ContinuousAt (H.tailSweep∘J) z :=
    ContinuousAt.comp (g:=fun a:ℝ×M=>H.flow.eval a.1 a.2)
      (f:=fun y:V4=>((J y).1,H.selectedEnd.ι (J y).2)) H.flow_smooth.continuous.continuousAt both
  have out : ContinuousAt (fun y:V4=>‖(J y).2‖) z :=
    (continuous_norm.comp (continuous_snd.comp J.continuous)).continuousAt
  exact (out.eventually (Ioi_mem_nhds hx)).and
    (event.eventually ((isOpen_extChartAt_source p).mem_nhds hp))

end
end EMClassification
#print axioms EMClassification.norm_tail_jacobian_det_continuousAt
#print axioms EMClassification.ClassificationInput.norm_actual_tail_chart_source_germ

