import TOD2_NORM_HARMONIC_ACTUAL_TRUE_REST_FOUR_COORDINATE_MAP_R3
import TOD2_NORM_HARMONIC_ACTUAL_FIXED_REST_METRIC_PULL_JETS_R3
import TOD2_NORM_ORIGINAL_HARMONIC_MONOPOLE_ISOTROPIC_ROWS_R2

/-! The normalizing congruence gives exactly the Minkowski matrix,
rather than a new reference metric with a free mixed row. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem norm_original_raw_limit_pair_reads_time_and_space
    (a:ℝ) (m:SpaceModel) (u v:SpaceTimeModel) :
    let x:=normOriginalTailFrame.symm u
    let y:=normOriginalTailFrame.symm v
    chartB (fun _=>normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i)) 0 u v=
      -(a^2)*x.1*y.1+a*x.1*(inner ℝ m y.2)+a*y.1*(inner ℝ m x.2)+inner ℝ x.2 y.2 := by
  intro x y
  have X : x.1=u 0 := by change (1:ℝ)*u 0=u 0;ring
  have Y : y.1=v 0 := by change (1:ℝ)*v 0=v 0;ring
  have X' (i:Ix3) : x.2 i=u i.succ := rfl
  have Y' (i:Ix3) : y.2 i=v i.succ := rfl
  rw [chartB_eval,X,Y]
  simp only [PiLp.inner_apply,X',Y',RCLike.inner_apply,conj_trivial,Fin.sum_univ_four,Fin.sum_univ_three]
  have V : normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i)=
      !![-(a^2),a*m 0,a*m 1,a*m 2; a*m 0,1,0,0; a*m 1,0,1,0; a*m 2,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [V]
  norm_num
  ring

theorem norm_original_rest_flat_pair_reads_time_and_space (u v:SpaceTimeModel) :
    let x:=normOriginalTailFrame.symm u
    let y:=normOriginalTailFrame.symm v
    chartB (fun _=>originalRestFlatMetric) 0 u v= -x.1*y.1+inner ℝ x.2 y.2 := by
  intro x y
  have X : x.1=u 0 := by change (1:ℝ)*u 0=u 0;ring
  have Y : y.1=v 0 := by change (1:ℝ)*v 0=v 0;ring
  have X' (i:Ix3) : x.2 i=u i.succ := rfl
  have Y' (i:Ix3) : y.2 i=v i.succ := rfl
  rw [chartB_eval,X,Y]
  simp only [PiLp.inner_apply,X',Y',RCLike.inner_apply,conj_trivial,Fin.sum_univ_four,Fin.sum_univ_three]
  norm_num [originalRestFlatMetric]
  ring

set_option maxHeartbeats 1800000 in
theorem norm_original_true_constant_rest_congruence_is_Minkowski
    (a:ℝ) (a0:0<a) (m:SpaceModel) :
    normActualRestFixedMatrixPull
      (fluxTransferMatrix (normOriginalRestActualFourFrame a a0 m).symm.toContinuousLinearMap)
      (normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i))=originalRestFlatMetric := by
  let C:=normOriginalRestActualFourFrame a a0 m
  let L:=C.symm.toContinuousLinearMap
  have E (u v:SpaceTimeModel) :
      chartB (fun _=>originalRestFlatMetric) 0 (C u) (C v)=
      chartB (fun _=>normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i)) 0 u v := by
    rw [norm_original_rest_flat_pair_reads_time_and_space,norm_original_raw_limit_pair_reads_time_and_space]
    have F (x:SpaceTimeModel) :
        normOriginalTailFrame.symm (C x)=normOriginalRestTrueConstantMap a m (normOriginalTailFrame.symm x) := by
      change normOriginalTailFrame.symm
        (normOriginalTailFrame ((normOriginalRestPhysicalFrame a a0 m) (normOriginalTailFrame.symm x)))=_
      rw [normOriginalTailFrame.symm_apply_apply]
      rfl
    rw [F,F]
    exact norm_original_actual_rest_constant_map_reads_same_limit a m
      (normOriginalTailFrame.symm u) (normOriginalTailFrame.symm v)
  ext i j
  change ((fluxTransferMatrix L).transpose*
      normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i)*fluxTransferMatrix L) i j=_
  rw [fluxTransferMatrix_pair (fun _=>normOriginalRawStationaryFlatMatrix (-(a^2)) (fun i=>a*m i)) 0 L i j]
  have W := E (C.symm (eAxis i)) (C.symm (eAxis j))
  rw [C.apply_symm_apply,C.apply_symm_apply] at W
  exact W.symm.trans (chartB_axes (fun _=>originalRestFlatMetric) 0 i j)

end
end EMClassification
#print axioms EMClassification.norm_original_raw_limit_pair_reads_time_and_space
#print axioms EMClassification.norm_original_rest_flat_pair_reads_time_and_space
#print axioms EMClassification.norm_original_true_constant_rest_congruence_is_Minkowski

