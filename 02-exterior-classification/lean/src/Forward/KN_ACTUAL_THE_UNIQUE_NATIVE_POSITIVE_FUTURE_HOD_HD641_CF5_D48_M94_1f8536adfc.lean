import integration_tod3.RecoveryActualTrueProductOrientedNormalFrame
import integration_tod3.SpinActualNativeFrameConnection
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry StationaryRicci
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

def knActualNativeHorizontalSpinTetradVectors (G:Cov2) (z:SpaceTimeModel):Ix4→SpaceTimeModel:=
  Fin.cases (restMassTrueGraphNormal G z) (fun i=>restSpatialToSpaceTime (WithLp.toLp 2 (fun j=>actualSpinFrame (restMassPhysicalSpatialBlock G z) j i)))

def knActualNativeHorizontalSpinTetrad (G:Cov2) (z:SpaceTimeModel):FourMatrix:=(normFrameRows (knActualNativeHorizontalSpinTetradVectors G z)).transpose

theorem kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice
    (G:Cov2) (z:SpaceTimeModel) (M:MetricConnectionAt G z) (L:(G z).det<0) (sym:(G z).transpose=G z)
    (pos:∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) u):
    let J:=knActualNativeHorizontalSpinTetrad G z
    0<restMassTrueGraphLapse G z ∧ 0<J.det ∧ ηLorentzFour=J.transpose*G z*J ∧
      (∀i:Ix3,J 0 i.succ=0) ∧ J *ᵥ frameUnit 0=(restMassTrueGraphNormal G z).ofLp ∧
      actualRecoveryNativeSpatialFrameBlock J=actualSpinFrame (restMassPhysicalSpatialBlock G z):=by
  intro J
  let h := restMassPhysicalSpatialBlock G z
  let B := actualSpinCoframe h
  let P := actualSpinFrame h
  have hSym (i j : Ix3) : h i j=h j i :=
    congrArg (fun F : Matrix Ix4 Ix4 ℝ=>F j.succ i.succ) sym
  obtain ⟨Gram,hB⟩ := actual_spin_coframe_gram_positive h hSym pos
  have hD : 0<h.det := by
    rw [←Gram,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos hB hB
  have T : P.transpose*h*P=1 := by
    have BP : B*P=1 := (actual_spin_coframe_dual_exact h hSym pos).1
    rw [←Gram]
    calc
      P.transpose*(B.transpose*B)*P=(B*P).transpose*(B*P) := by
        rw [Matrix.transpose_mul]
        simp only [mul_assoc]
      _=_ := by rw [BP,Matrix.transpose_one,one_mul]
  let n := restMassTrueGraphNormal G z
  let e : Ix4→SpaceTimeModel := Fin.cases n
    (fun i=>restSpatialToSpaceTime (WithLp.toLp 2 (fun j=>P j i)))
  have R := rest_mass_true_graph_normal_really_future_and_unit G z M L hD
  have W (v : SpaceModel) : chartB G z n (restSpatialToSpaceTime v)=0 := by
    have H := rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G)
      (restMassTrueGraphLapse G) z (restSpatialToSpaceTime v) R.2.2.2
    change chartB G z n (restSpatialToSpaceTime v)= -(restMassTrueGraphLapse G z)*0 at H
    exact H.trans (mul_zero _)
  have E (i j : Ix3) : chartB G z (e i.succ) (e j.succ)=(1:SpinRealMatrix) i j := by
    change chartB G z (restSpatialToSpaceTime (WithLp.toLp 2 (fun a=>P a i)))
      (restSpatialToSpaceTime (WithLp.toLp 2 (fun b=>P b j)))=_
    rw [rest_mass_actual_spatial_lift_pair_only_true_spatial_block]
    have A := congrArg (fun Q : SpinRealMatrix=>Q i j) T
    rw [←A]
    unfold endMatrixPair
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  have ortho(i j:Ix4):chartB G z (e i) (e j)=normDFrame i j:=by
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases ?_ (fun b=>?_) j
      · change chartB G z n n=normDFrame 0 0
        simpa [normDFrame,normFrameSign] using R.2.2.1
      · change chartB G z n (restSpatialToSpaceTime (WithLp.toLp 2 (fun a=>P a b)))=normDFrame 0 b.succ
        rw [W]
        unfold normDFrame
        exact (Matrix.diagonal_apply_ne normFrameSign (Fin.succ_ne_zero b).symm).symm
    · refine Fin.cases ?_ (fun b=>?_) j
      · change chartB G z (restSpatialToSpaceTime (WithLp.toLp 2 (fun i=>P i a))) n=normDFrame a.succ 0
        rw [M.symm,W]
        unfold normDFrame
        exact (Matrix.diagonal_apply_ne normFrameSign (Fin.succ_ne_zero a)).symm
      · rw [E]
        by_cases h : a=b
        · subst b
          simp [normDFrame,normFrameSign]
        · rw [Matrix.one_apply,ite_eq_right h]
          unfold normDFrame
          exact (Matrix.diagonal_apply_ne normFrameSign (fun q=>h (Fin.succ_inj.mp q))).symm
  have sp(i:Ix3):J 0 i.succ=0:=rfl
  have jl:actualRecoveryNativeSpatialFrameBlock J=P:=by ext i j;rfl
  have col (Q:FourMatrix):Q *ᵥ frameUnit 0=fun i=>Q i 0:=by funext l;simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
  have jn:J *ᵥ frameUnit 0=n.ofLp:=(col J).trans rfl
  have block:J.det=J 0 0*(actualRecoveryNativeSpatialFrameBlock J).det:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [sp,actualRecoveryNativeSpatialFrameBlock,Fin.succAbove_zero]
  have eqd:B.det*P.det=1:=by simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det (actual_spin_coframe_dual_exact h hSym pos).1
  have pd:0<P.det:=by by_contra! neg;have nn:=mul_nonpos_of_nonneg_of_nonpos hB.le neg;linarith only [eqd,nn]
  have plus:0<J.det:=by rw [block,jl];exact mul_pos R.2.1 pd
  have gram:= (norm_frame_gram_from_actual_ortho G z e ortho).symm
  refine ⟨R.1,plus,?_,sp,jn,jl⟩
  change ηLorentzFour=(normFrameRows e).transpose.transpose*G z*(normFrameRows e).transpose
  simpa only [normDFrame_is_etaLorentz,Matrix.transpose_transpose,normFramePullMat] using gram

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice
