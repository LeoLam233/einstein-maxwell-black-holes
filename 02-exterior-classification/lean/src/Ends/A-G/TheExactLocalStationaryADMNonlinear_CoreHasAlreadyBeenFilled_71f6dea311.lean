import C30RSeatEndsTheGenuineNonlinearADMInterpolationOfTheActualTerminalModelsHasOneSmoothFirstJetAndRetainsExactlyItsOwnPhysicalDiagonalR4
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- This statement is local at the end. Constructing the actual continuation
on the uncut core (or a global admissible raw family) is not among its inputs. -/
theorem the_actual_diagonal_end_metric_is_fixed_by_the_nonlinear_lapse_gram_and_shift_interpolation_on_its_own_temporal_room_without_any_assumption_on_the_rest_of_the_core
    (G:Matrix Ix4 Ix4 ℝ)(χ:ℝ)(Gu:IsUnit G.det)(GS:G.transpose=G)(clock:(G⁻¹) 0 0<0):
    c30rTod5GenuineNativeTemporalCutoff G G χ=G:=by
  have eq:G=actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndSquaredLapse G) (actualFillingAdaptedSpatialMetric G)) (actualFillingReadOriginalADMShift G) 1:=by
    let a := -((G⁻¹) 0 0)⁻¹
    let h := actualFillingAdaptedSpatialMetric G
    let Z := actualFillingReadOriginalADMShift G
    have c0 : (G⁻¹) 0 0≠0 := clock.ne
    change G=actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) h) Z 1
    let D := actualFillingADMShiftMatrix G Z (-1)
    have Dm := actualFilling_shift_same_true_density_and_inverse_time_slot G Z (-1) Gu
    have Du : IsUnit D.det := Dm.1.symm ▸ Gu
    have DS : D.transpose=D := by
      unfold D actualFillingADMShiftMatrix actualRankMetric
      simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,GS,Matrix.mul_assoc]
    have inv₀ : (D⁻¹) 0 0=(G⁻¹) 0 0 := by
      simpa only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,mul_zero,add_zero,sub_zero] using Dm.2 0 0
    have invi (i : Ix3) : (D⁻¹) i.succ 0=0 := by
      rw [Dm.2]
      simp only [actualFillingADMSpatialShift,Fin.cases_zero,Fin.cases_succ,zero_mul,mul_zero,add_zero,sub_zero]
      change (G⁻¹) i.succ 0-(-1)*((-((G⁻¹) i.succ 0)/(G⁻¹) 0 0)*((G⁻¹) 0 0))=0
      field_simp [c0] <;> ring
    have Dcol (i : Ix4) : D i 0*(G⁻¹) 0 0=(1:Matrix Ix4 Ix4 ℝ) i 0 := by
      have eq := congrArg (fun K : R4=>K i 0) (Matrix.mul_nonsing_inv D Du)
      change (∑ j : Ix4,D i j*(D⁻¹) j 0)=(1:Matrix Ix4 Ix4 ℝ) i 0 at eq
      rw [Fin.sum_univ_succ,inv₀] at eq
      simpa only [invi,mul_zero,Finset.sum_const_zero,add_zero] using eq
    have D00 : D 0 0= -a := by
      have P : D 0 0*(G⁻¹) 0 0=1 := by simpa only [Matrix.one_apply,ite_true] using Dcol 0
      change D 0 0=-(-((G⁻¹) 0 0)⁻¹)
      rw [neg_neg,inv_eq_one_div]
      exact (eq_div_iff c0).mpr P
    have Di (i : Ix3) : D i.succ 0=0 := by
      have P := Dcol i.succ
      rw [Matrix.one_apply,if_neg (Fin.succ_ne_zero i)] at P
      exact (mul_eq_zero.mp P).resolve_right c0
    have Dj (i : Ix3) : D 0 i.succ=0 :=
      (congrArg (fun K : R4=>K i.succ 0) DS).trans (Di i)
    let W := actualFillingADMShear Z (-1)
    have Dpair : D=W.transpose*G*W := by
      unfold D W actualFillingADMShear actualFillingADMShiftMatrix actualRankMetric
      simp only [one_smul]
    have Wij (i : Ix4) (j : Ix3) : W i j.succ=if i=j.succ then 1 else 0 := by
      simp only [W,actualFillingADMShear,actualRankA,Matrix.add_apply,rankTerm_slot,
        actualFillingADMTimeCovector,Fin.cases_succ,zero_div,mul_zero,add_zero,Matrix.one_apply]
    have DSpa (i j : Ix3) : D i.succ j.succ=h i j := by
      have left (k : Ix4) : (W.transpose*G) i.succ k=G i.succ k := by
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply,Wij,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [Dpair,Matrix.mul_apply]
      simp only [left,Wij,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] <;> rfl
    have diag : D=c30rTod5ActualTimeSpatialBlock (-a) h := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact D00
      · exact Dj _
      · exact Di _
      · exact DSpa _ _
  
    rw [←diag]
    change G=actualFillingADMShiftMatrix (actualFillingADMShiftMatrix G Z (-1)) Z 1
    rw [actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter,neg_add_cancel]
    have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
      ext i j
      simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
      add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  have l:c30rTod5NativeTemporalEndpointMixedSquaredLapse G G χ=c30rTod5NativeTemporalEndSquaredLapse G:=by
    unfold c30rTod5NativeTemporalEndpointMixedSquaredLapse;ring
  have h:c30rTod5NativeTemporalEndpointMixedGram G G χ=actualFillingAdaptedSpatialMetric G:=by
    unfold c30rTod5NativeTemporalEndpointMixedGram
    rw [←add_smul,sub_add_cancel,one_smul]
  have b:c30rTod5NativeTemporalEndpointMixedShift G G χ=actualFillingReadOriginalADMShift G:=by
    funext k;unfold c30rTod5NativeTemporalEndpointMixedShift;ring
  rw [c30rTod5GenuineNativeTemporalCutoff,l,h,b]
  exact eq.symm


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_diagonal_end_metric_is_fixed_by_the_nonlinear_lapse_gram_and_shift_interpolation_on_its_own_temporal_room_without_any_assumption_on_the_rest_of_the_core
