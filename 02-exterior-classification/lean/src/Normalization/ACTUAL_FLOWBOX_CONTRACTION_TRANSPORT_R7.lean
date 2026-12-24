import TOD2_NORM_ORIGINAL_TAIL_WRITTEN_TENSOR_MATRIX_R5
import TOD2_NORM_ORIGINAL_FIXED_TWIST_LIFTED_FORM
import TOD4_ACTUAL_MAXWELL_CLOSED_R3

/-! Native Cartesian time axis is exactly T, not a normalized
observer. The same all-slot physical tensor pullback therefore
identifies its contraction as a genuine pulled ambient one-form. -/
namespace EMClassification
open Set Filter Function Tod4 Matrix
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_cartesianWrittenTail_actual_time_axis :
    normOriginalTailFrame.symm (eAxis (0:Ix4))=((1:ℝ),(0:E)) := by
  obtain ⟨time,space⟩ := nullArea_fluxBoxFrame_one_symm_coords (eAxis (0:Ix4))
  apply Prod.ext
  · exact time.trans (by rfl : (eAxis (0:Ix4)) 0 = 1)
  · ext i
    change (normOriginalTailFrame.symm (eAxis (0:Ix4))).2 i=0
    rw [show (normOriginalTailFrame.symm (eAxis (0:Ix4))).2 i=
      eAxis (0:Ix4) i.succ from space i]
    simp [eAxis,i.succ_ne_zero]

theorem norm_chart_covector_eq_from_axes (A B : SectionCovector V4) (z : V4)
    (eq : ∀i:Ix4,A z (eAxis i)=B z (eAxis i)) : A z=B z := by
  apply ContinuousLinearMap.ext
  intro u
  rw [←sum_smul_eAxis u,map_sum,map_sum]
  simp only [map_smul,eq]

theorem norm_contractTwo_true_chartB_form (V : V4→V4) (Q : Cov2) (z : V4) :
    normCoordSectionForm (contractTwo (fun y i=>V y i) Q) z=chartB Q z (V z) := by
  change normCoordSectionForm (contractTwo (fun y i=>V y i) Q) z=
    (fun y=>chartB Q y (V y)) z
  apply norm_chart_covector_eq_from_axes
  intro i
  rw [norm_coord_section_form_read_axis]
  exact (chartB_argRightAxis Q z (V z) i).symm

theorem norm_chart_time_contraction_from_actual_matrix
    (P V : V4→V4) (S Q : Cov2) (z : V4)
    (time : fderiv ℝ P z (eAxis (0:Ix4))=V (P z))
    (matrix : let J := fluxTransferMatrix (fderiv ℝ P z)
      S z=J.transpose*Q (P z)*J) :
    chartB S z (eAxis (0:Ix4))=sectionPullOne P (fun y=>chartB Q y (V y)) z := by
  change (fun y=>chartB S y (eAxis (0:Ix4))) z=
    sectionPullOne P (fun y=>chartB Q y (V y)) z
  refine norm_chart_covector_eq_from_axes (fun y=>chartB S y (eAxis (0:Ix4)))
    (sectionPullOne P (fun y=>chartB Q y (V y))) z (fun i=>?_ )
  change chartB S z (eAxis (0:Ix4)) (eAxis i)=sectionPullOne P (fun y=>chartB Q y (V y)) z (eAxis i)
  rw [chartB_axes,matrix,fluxTransferMatrix_pair,time]
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_tailChart_generator_exact
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : V4)
    (hx : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source) :
    fderiv ℝ (H.normRealTailChart p) z (eAxis (0:Ix4))=
      writtenGenerator H.flow p (H.normRealTailChart p z) := by
  let a := normOriginalTailFrame.symm z
  let x := H.tailSweep a
  let e := extChartAt STModel p
  have target : H.normRealTailChart p z∈e.target := e.map_source hp
  have reg := (H.norm_original_tailWrite_contDiffAt p a.1 a.2 hx hp).differentiableAt (by simp)
  have der : fderiv ℝ (H.normRealTailChart p) z=
      (fderiv ℝ (H.tailWrite p) a).comp normOriginalTailFrame.symm.toContinuousLinearMap :=
    (reg.hasFDerivAt.comp z normOriginalTailFrame.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [der,writtenGenerator_eq_actual H p _ target]
  change fderiv ℝ (H.tailWrite p) a (normOriginalTailFrame.symm (eAxis (0:Ix4)))=
    chartForward p (e.symm (e x)) (H.T (e.symm (e x)))
  rw [norm_cartesianWrittenTail_actual_time_axis,e.left_inv hp]
  have slots : fderiv ℝ (H.tailWrite p) a (1,0)=
      chartForward p x ((1:ℝ) • H.T x+H.tailSpatial a.1 a.2 0) :=
    H.tailWrite_slots p (t:=a.1) (u:=a.2) hx hp 1 0
  have zr : H.tailSpatial a.1 a.2 0=0 := (H.tailSpatial a.1 a.2).map_zero
  rw [slots,zr,add_zero,one_smul]

end
end EMClassification
#print axioms EMClassification.norm_chart_time_contraction_from_actual_matrix
#print axioms EMClassification.ClassificationInput.norm_real_tailChart_generator_exact

