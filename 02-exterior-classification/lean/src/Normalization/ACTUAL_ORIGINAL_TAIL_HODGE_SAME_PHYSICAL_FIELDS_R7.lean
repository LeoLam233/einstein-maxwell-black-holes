import TOD2_NORM_ACTUAL_TAIL_ARBITRARY_FORM_SAME_CUT_R6
import integration_tod3.RestActualBornHarmonicPhysicalChart

/-! The original magnetic primitive is paired with this actual
signed Hodge, not a fresh field or a fresh gauge. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_det_sign_transports_positive
    (s d:ℝ) (S:s=1∨s= -1) (D:d≠0) :
    0<(s*restMassActualDetOrientation d)*s*d := by
  have h : restMassActualDetOrientation d*d=|d| := by
    rcases lt_or_gt_of_ne D with h|h
    · unfold restMassActualDetOrientation
      rw [abs_of_neg h,div_neg,div_self D]
      ring
    · unfold restMassActualDetOrientation
      rw [abs_of_pos h,div_self D,one_mul]
  rcases S with S|S <;> rw [S] <;> nlinarith only [h,abs_pos.mpr D]

theorem ClassificationInput.norm_actual_raw_tail_signed_hodge_reads_original_same_dual
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (R:ℝ) (RH:H.R≤R) (Floor:∀x:SpaceModel,R<‖x‖→H.TailFloor x) :
    ∃ σ:ℝ,(σ=1∨σ= -1) ∧
      ∀ z:SpaceTimeModel,R<‖(normOriginalTailFrame.symm z).2‖→
        H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F) z =
          physicalPointDual (H.normRealTailWrittenTensor H.g z) (H.normRealTailWrittenTensor H.F z) σ := by
  obtain ⟨σ,S,HS⟩ := H.norm_actual_tail_fixed_same_orientation o R RH Floor
  refine ⟨σ,S,?_⟩
  intro z Z
  let x:=(normOriginalTailFrame.symm z).2
  let u:=normOriginalTailFrame (0,x)
  have R0 : R<‖(normOriginalTailFrame.symm u).2‖ := by
    rw [show normOriginalTailFrame.symm u=(0,x) from normOriginalTailFrame.symm_apply_apply _]
    exact Z
  have P0 : H.normTailPhysicalPoint u=H.selectedEnd.ι x := by
    rw [ClassificationInput.normTailPhysicalPoint,
      show normOriginalTailFrame.symm u=(0,x) from normOriginalTailFrame.symm_apply_apply _]
    exact H.flow.zero _
  let p:=H.selectedEnd.ι x
  let e:=extChartAt STModel p
  let y:=H.normRealTailChart p u
  let K:=fluxTransferMatrix (fderiv ℝ (H.normRealTailChart p) u)
  let s:=o.sign p y
  have hp : p∈e.source:=mem_extChartAt_source p
  have hp' : H.normTailPhysicalPoint u∈e.source:=P0.symm ▸ hp
  have yEq : y=e p := (H.norm_realTailChart_read p u).trans (congrArg e P0)
  have yT : y∈e.target := yEq.symm ▸ e.map_source hp
  have yD : e.symm y∈H.outside := by
    rw [yEq,e.left_inv hp]
    change H.selectedEnd.ι x∈H.outside
    rw [←P0]
    exact H.norm_actual_tail_physical_point_mem_outside u (RH.trans_lt R0)
  have s1 := o.sign_unit p y yT yD
  have G := H.norm_actual_tail_matrix_pull_on_the_same_original_cut H.g p x (RH.trans_lt Z) hp
  have F := H.norm_actual_tail_matrix_pull_on_the_same_original_cut H.F p x (RH.trans_lt Z) hp
  have A := H.norm_actual_tail_matrix_pull_on_the_same_original_cut
    (actualOrientedDual o H.g H.F) p x (RH.trans_lt Z) hp
  have hg : (coordTensor H.g p y).det<0 := actualWritten_lorentz_det_negative H.g H.lorentz p yT
  have J0 : K.det≠0 := H.norm_real_tailChart_matrix_nonsingular p u (RH.trans_lt R0) (Floor _ R0) hp'
  have hgu : Matrix.det (H.normRealTailWrittenTensor H.g u)<0 := by
    change H.normRealTailWrittenTensor H.g u=K.transpose*coordTensor H.g p y*K at G
    rw [G,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    nlinarith only [hg,mul_neg_of_neg_of_pos hg (sq_pos_of_ne_zero J0)]
  have SE := HS u R0 p hp'
  unfold ClassificationInput.normTailActualTransferSign ClassificationInput.normTailRealJacobianDet at SE
  rw [actualOrientationJacobian_matrix_eq_flux] at SE
  change s*restMassActualDetOrientation K.det=σ at SE
  have SP : 0<σ*s*K.det := SE ▸ norm_actual_det_sign_transports_positive s K.det s1 J0
  have L := physicalPointDual_covariant _ _ _ _ K σ s S s1 hg hgu G F SP
  have Q : coordTensor (actualOrientedDual o H.g H.F) p y =
      physicalPointDual (coordTensor H.g p y) (coordTensor H.F p y) s := by
    ext i j
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o H.g H.F H.lorentz p y yT yD i j
  change H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F) u=K.transpose*
    coordTensor (actualOrientedDual o H.g H.F) p y*K at A
  rw [Q,←L] at A
  rw [H.norm_actual_tail_written_stationary_reset_to_original_cut] at A
  have G' := H.norm_actual_tail_written_stationary_reset_to_original_cut H.g z
  have F' := H.norm_actual_tail_written_stationary_reset_to_original_cut H.F z
  change H.normRealTailWrittenTensor H.g u=H.normRealTailWrittenTensor H.g z at G'
  change H.normRealTailWrittenTensor H.F u=H.normRealTailWrittenTensor H.F z at F'
  rwa [G',F'] at A

end
end EMClassification
#print axioms EMClassification.norm_actual_det_sign_transports_positive
#print axioms EMClassification.ClassificationInput.norm_actual_raw_tail_signed_hodge_reads_original_same_dual
