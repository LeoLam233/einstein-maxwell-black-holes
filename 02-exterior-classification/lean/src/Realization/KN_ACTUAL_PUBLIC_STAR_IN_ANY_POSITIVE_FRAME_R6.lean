
import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_POSITIVE_FRAME_TRANSITION_R4
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! The exact published KNPointStar does not depend on the positive
frame chosen by its implementation. The proof uses the metric and
unit Faraday tensor in the very same physical tangent space. -/
namespace EMClassification.KNConverse
open Set Function Matrix ConverseGlue Tod4 EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualPublicFrameMatrix (x:KNCarrier)
    (K:TangentSpace KNLocalModel x→L[ℝ]TangentSpace KNLocalModel x→L[ℝ]ℝ)
    (B:E≃L[ℝ]TangentSpace KNLocalModel x) : Mat4 :=
  fun i j=>K (B (eAxis i)) (B (eAxis j))

theorem kn_actual_public_frame_bilinear_reads_same_field
    (x:KNCarrier) (K:TangentSpace KNLocalModel x→L[ℝ]TangentSpace KNLocalModel x→L[ℝ]ℝ)
    (B:E≃L[ℝ]TangentSpace KNLocalModel x) (u v:E) :
    chartB (fun _=>knActualPublicFrameMatrix x K B) 0 u v=K (B u) (B v) := by
  rw [chartB_eval]
  conv_rhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs=>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  unfold knActualPublicFrameMatrix
  ring

theorem kn_actual_public_both_tensor_blocks_change_by_same_frame
    (x:KNCarrier) (K:TangentSpace KNLocalModel x→L[ℝ]TangentSpace KNLocalModel x→L[ℝ]ℝ)
    (B C:E≃L[ℝ]TangentSpace KNLocalModel x) :
    let J:=knActualPublicRelativeFrameMatrix x B C
    knActualPublicFrameMatrix x K C=J.transpose*knActualPublicFrameMatrix x K B*J := by
  intro J
  let L:E→L[ℝ]E:=B.symm.toContinuousLinearMap.comp C.toContinuousLinearMap
  let F:Cov2:=fun _=>knActualPublicFrameMatrix x K B
  have J₀ : actualChartJacobian L 0=J:=by
    ext i j
    rw [actual_axis_jacobian L 0 L.differentiableAt,L.fderiv]
    rfl
  apply Matrix.ext
  intro i j
  have H:=actual_coordinate_pull_reads_same_true_bilinear L F (0:E) L.differentiableAt (eAxis i) (eAxis j)
  rw [chartB_axes] at H
  -- State the matrix evaluation explicitly to keep tangent types fixed.
  have Q :
      ((actualChartJacobian L 0).transpose*F (L 0)*actualChartJacobian L 0) i j=
        chartB F (L 0) (fderiv ℝ L 0 (eAxis i)) (fderiv ℝ L 0 (eAxis j)):=H
  rw [J₀,L.fderiv,map_zero,kn_actual_public_frame_bilinear_reads_same_field] at Q
  change K (C (eAxis i)) (C (eAxis j))=((J.transpose*F 0*J) i j)
  have T (u:E):B (L u)=C u:=B.apply_symm_apply _
  rw [T,T] at Q
  exact Q.symm

theorem kn_actual_public_KNPointStar_reads_any_same_positive_physical_frame
    (p:KNParameters) (x:KNCarrier) (X:x∈KNregion p)
    (g F:TangentSpace KNLocalModel x→L[ℝ]TangentSpace KNLocalModel x→L[ℝ]ℝ)
    (Bg:∀u v,g u v=p.metric (KNchartPoint p X) (KNslots x u) (KNslots x v))
    (BF:∀u v,F u v=p.unitElectricRaw (KNchartPoint p X) (KNslots x u) (KNslots x v))
    (B:E≃L[ℝ]TangentSpace KNLocalModel x) (Bpos:0<productOrientation x B)
    (D:(knActualPublicFrameMatrix x g B).det<0)
    (u v:TangentSpace KNLocalModel x) :
    KNPointStar p x u v=
      matrixBilinear (physicalPointDual (knActualPublicFrameMatrix x g B)
        (knActualPublicFrameMatrix x F B) 1) (B.symm u) (B.symm v) := by
  classical
  have W : ∃ C:E≃L[ℝ]TangentSpace KNLocalModel x, 0<productOrientation x C:=⟨B,Bpos⟩
  let C:=Classical.choose W
  have CP:0<productOrientation x C:=Classical.choose_spec W
  let J:=knActualPublicRelativeFrameMatrix x B C
  have JP:0<J.det:=by
    have H:=kn_actual_public_product_orientation_relative_frame_matrix x B C
    change productOrientation x C=productOrientation x B*J.det at H
    rw [H] at CP
    exact pos_of_mul_pos_right CP Bpos.le
  have Rg:=kn_actual_public_both_tensor_blocks_change_by_same_frame x g B C
  have Rf:=kn_actual_public_both_tensor_blocks_change_by_same_frame x F B C
  have D₁:(knActualPublicFrameMatrix x g C).det<0:=by
    change knActualPublicFrameMatrix x g C=J.transpose*knActualPublicFrameMatrix x g B*J at Rg
    rw [Rg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg JP D) JP
  have HD := physicalPointDual_covariant _ _ _ _ J 1 1 (Or.inl rfl) (Or.inl rfl) D D₁ Rg Rf
    (by simpa only [one_mul] using JP)
  let GC:Cov2:=fun _=>knActualPublicFrameMatrix x g C
  let FC:Cov2:=fun _=>knActualPublicFrameMatrix x F C
  have hC : hodgeTwo GC FC 0=physicalPointDual (GC 0) (FC 0) 1:=by
    ext i j
    rw [physicalPointDual_eq_coord GC FC 0,one_mul]
  have eval : KNPointStar p x u v=matrixBilinear (hodgeTwo GC FC 0) (C.symm u) (C.symm v):=by
    unfold KNPointStar
    rw [dite_eq_left X,dite_eq_left W]
    have I:(fun (_:E) i j=>p.metric (KNchartPoint p X) (KNslots x (C (eAxis i)))
        (KNslots x (C (eAxis j))))=GC:=by funext z i j; exact (Bg _ _).symm
    have K:(fun (_:E) i j=>p.unitElectricRaw (KNchartPoint p X) (KNslots x (C (eAxis i)))
        (KNslots x (C (eAxis j))))=FC:=by funext z i j; exact (BF _ _).symm
    change matrixBilinear (hodgeTwo _ _ 0) (C.symm u) (C.symm v)=_
    rw [I,K]
  rw [eval,hC]
  change matrixBilinear (physicalPointDual (knActualPublicFrameMatrix x g C)
    (knActualPublicFrameMatrix x F C) 1) (C.symm u) (C.symm v)=_
  rw [HD]
  let L:E→L[ℝ]E:=B.symm.toContinuousLinearMap.comp C.toContinuousLinearMap
  let G:Cov2:=fun _=>physicalPointDual (knActualPublicFrameMatrix x g B) (knActualPublicFrameMatrix x F B) 1
  have JK:actualChartJacobian L 0=J:=by
    ext i j
    rw [actual_axis_jacobian L 0 L.differentiableAt,L.fderiv]
    rfl
  have H:=actual_coordinate_pull_reads_same_true_bilinear L G (0:E) L.differentiableAt (C.symm u) (C.symm v)
  change chartB (fun _=>(actualChartJacobian L 0).transpose*G (L 0)*actualChartJacobian L 0)
    0 (C.symm u) (C.symm v)=chartB G (L 0) (fderiv ℝ L 0 (C.symm u)) (fderiv ℝ L 0 (C.symm v)) at H
  rw [JK,L.fderiv,chartB_eval,chartB_eval] at H
  change _=matrixBilinear (G 0) (B.symm u) (B.symm v)
  have r (w:TangentSpace KNLocalModel x):L (C.symm w)=B.symm w:=
    congrArg B.symm (C.apply_symm_apply w)
  rw [r,r,map_zero] at H
  simpa only [matrixBilinear,mul_assoc,G] using H

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_public_frame_bilinear_reads_same_field
#print axioms EMClassification.KNConverse.kn_actual_public_both_tensor_blocks_change_by_same_frame
#print axioms EMClassification.KNConverse.kn_actual_public_KNPointStar_reads_any_same_positive_physical_frame
