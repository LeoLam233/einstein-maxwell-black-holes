import TOD2_REALIZATION_MP_ACTUAL_SAME_NATIVE_TIME_ACTION_ON_OVERLAP_R3

/-! The actual original Cartesian MP exterior is exactly the
physical stationary product, with unchanged spatial punctures. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1030000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualOriginalNativeCartesianStationaryProduct (P:MPCenters k) :
    ℝ×P.Exterior≃ₜP.actualMPExteriorOpen where
  toFun z:=⟨actualMPAssembleCartesian (z.1,z.2.val),by
    change normMPNativeSpatialProjection (actualMPAssembleCartesian (z.1,z.2.val))∉range P.center
    rw [(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2]
    rintro ⟨i,H⟩
    exact z.2.property i H.symm⟩
  invFun x:=(axisRead 0 x.val,⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩)
  left_inv z:=by
    refine Prod.ext (actual_mp_assemble_cartesian_reads_both_true_coordinates _).1 ?_
    exact Subtype.ext (actual_mp_assemble_cartesian_reads_both_true_coordinates _).2
  right_inv x:=Subtype.ext (actual_mp_assemble_cartesian_recovers_same_original_point x.val)
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact actual_mp_assemble_cartesian_is_continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun:=by
    apply Continuous.prodMk
    · exact (axisRead 0).continuous.comp continuous_subtype_val
    · exact (normMPNativeSpatialProjection.continuous.comp continuous_subtype_val).subtype_mk _

theorem mp_actual_original_native_product_true_time_action
    (P:MPCenters k) (t:ℝ) (z:ℝ×P.Exterior) :
    P.mpActualNativeCartesianTimeTranslation t (P.mpActualOriginalNativeCartesianStationaryProduct z)=
      P.mpActualOriginalNativeCartesianStationaryProduct (t+z.1,z.2) := by
  apply Subtype.ext
  change t • eAxis 0+actualMPAssembleCartesian (z.1,z.2.val)=
    actualMPAssembleCartesian (t+z.1,z.2.val)
  unfold actualMPAssembleCartesian
  rw [add_smul,add_assoc]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mpActualOriginalNativeCartesianStationaryProduct
#print axioms EMClassification.MPCenters.mp_actual_original_native_product_true_time_action
