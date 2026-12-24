import integration_tod3.RecoveryActualTheOriginalStaticElectricWedgeHasTheTrueSpatialMaxwellHodgeDensityForItsLogLapse
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! In an arbitrary ADM frame the two shift-quadratic terms in F^i0
cancel. An equivalent proof uses the triangular shear (t,v)↦(t,v+tX):
its determinant is 1, it fixes dt∧du, and a pulled two-form has
unchanged spatial slots. Thus the true Maxwell spatial Hodge flux is
the intrinsic h-divergence density without X=0 or du(X)=0. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5300000

def knActualUnitDetADMShear (X:Tangent):FourMatrix:=fun i j=>
  Fin.cases (Fin.cases 1 X i) (fun a=>if i=a.succ then 1 else 0) j

theorem kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots
    (X:Tangent) (B:FourMatrix):
    let J:=knActualUnitDetADMShear X
    J.det=1 ∧ ∀i j:Ix3,(J.transpose*B*J) i.succ j.succ=B i.succ j.succ := by
  intro J
  have off (j:Ix3):J 0 j.succ=0:=by simp [J,knActualUnitDetADMShear,Ne.symm (Fin.succ_ne_zero j)]
  have sub:J.submatrix Fin.succ Fin.succ=1:=by ext i j;simp [J,knActualUnitDetADMShear,Matrix.submatrix,Matrix.one_apply]
  have det:J.det=1:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [off,sub,show J 0 0=1 from rfl]
  refine ⟨det,?_⟩
  intro i j
  have left (a:Ix4):(J.transpose*B) i.succ a=B i.succ a:=by
    simp [Matrix.mul_apply,Matrix.transpose_apply,J,knActualUnitDetADMShear]
  rw [Matrix.mul_apply]
  simp [left,J,knActualUnitDetADMShear]

theorem kn_actual_the_genuine_negative_temporal_electric_wedge_is_unchanged_by_the_entire_nonzero_physical_ADM_shift
    (X p:Tangent) (N:ℝ):
    let J:=knActualUnitDetADMShear X
    let F:=actualRecoveryStaticElectricSlots (-N) p
    J.transpose*F*J=F := by
  intro J F
  let B:=J.transpose*F*J
  have ff:F.transpose= -F:=by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i <;>
      simp [F,actualRecoveryStaticElectricSlots,Matrix.transpose_apply]
  have skew:B.transpose= -B:=by
    simp only [B,Matrix.transpose_mul,Matrix.transpose_transpose,ff,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have skewAt (i j:Ix4):B i j= -B j i:=congrArg (fun a:FourMatrix=>a j i) skew
  have z:B 0 0=0:=by linarith only [skewAt 0 0]
  have row (j:Ix3):B 0 j.succ=F 0 j.succ:=by
    have a:(J.transpose*F) 0 j.succ=F 0 j.succ:=by
      simp [Matrix.mul_apply,Matrix.transpose_apply,J,F,knActualUnitDetADMShear,actualRecoveryStaticElectricSlots,Fin.sum_univ_succ]
    calc
      _=(J.transpose*F) 0 j.succ:=by simp [B,Matrix.mul_apply,J,knActualUnitDetADMShear]
      _=_:=a
  have ss:= (kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X F).2
  change B=F
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
  · exact z
  · exact row k
  · rw [skewAt,row];rfl
  · exact ss l k

theorem kn_actual_the_original_spatial_Hodge_flux_of_the_true_electric_wedge_is_independent_of_every_rotating_shift_component
    (N:ℝ) (h:SpinRealMatrix) (X p:Tangent) (np:0<N) (hp:0<h.det) (i:Ix3):
    let J:=knActualUnitDetADMShear X
    let G:=J.transpose*actualRecoveryStaticBlock (N^2) h*J
    let F:=actualRecoveryStaticElectricSlots (-N) p
    physicalPointDual G F 1 (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=
      Real.sqrt h.det*(∑j:Ix3,h⁻¹ i j*p j) := by
  intro J G F
  let g:=actualRecoveryStaticBlock (N^2) h
  have ds:J.det=1:=(kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X F).1
  have d:g.det<0:=by rw [show g.det= -(N^2)*h.det from actual_recovery_the_original_static_metric_determinant_is_minus_lapse_squared_times_its_own_spatial_volume N h];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos np)) hp
  have ds':G.det<0:=by
    change (J.transpose*g*J).det<0
    simpa only [Matrix.det_mul,Matrix.det_transpose,ds,one_mul,mul_one] using d
  have T:=physicalPointDual_covariant g G F F J 1 1 (Or.inl rfl) (Or.inl rfl) d ds' rfl
    (kn_actual_the_genuine_negative_temporal_electric_wedge_is_unchanged_by_the_entire_nonzero_physical_ADM_shift X p N).symm
    (by rw [ds];norm_num)
  have a:= (kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X (physicalPointDual g F 1)).2
  rw [T,a]
  simpa only [one_mul] using actual_recovery_native_static_Maxwell_Hodge_on_the_real_slice_is_exactly_its_oriented_log_lapse_flux_density N h p np hp 1 i

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_spatial_Hodge_flux_of_the_true_electric_wedge_is_independent_of_every_rotating_shift_component
