
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_BL_MODEL_READS_TRUE_FIVE_SLOTS_R5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_CARTESIAN_FIVE_SLOTS_R5
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_BLOCK_TRUE_PRODUCT_ORIENTATION_R2
import TOD2_REALIZATION_ACTUAL_OPEN_SUBMANIFOLD_INCLUSION_TANGENT_IDENTITY_R2
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6

/-! The smooth Cartesian chart produces a positive true public
physical frame at every point, even at the rotation axes. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_published_Cartesian_frame_has_exact_slots_and_positive_orientation
    (p:KNParameters) :
    let P:=p.toPhysicalConverse
    let X:=KNExteriorCarrier P
    let U:=knActualShiftedFourCartesianOpen P
    let V:=knActualPublishedKNOpen p
    let a:=(knActualCartesianWrite P).symm
    let b:=knActualPublishedBLRead p
    let c:=a.trans b
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀z:U,∃ B:E≃L[ℝ]TangentSpace KNLocalModel (c z).val,
      B.toContinuousLinearMap=mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z∧
      (∀u:E,let S:=knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z u)
        KNslots (c z).val (B u)=(S.1.1,S.1.2,S.2))∧
      0<productOrientation (c z).val B := by
  intro P X U V a b c
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  change ∀z:U,_
  intro z
  obtain ⟨aa,as⟩:=kn_actual_entire_Cartesian_write_and_inverse_are_smooth P
  obtain ⟨bs,bi⟩:=kn_actual_published_open_read_are_smooth_actual_inverse p
  have cs:ContMDiff STModel KNLocalModel ∞ c:=bs.comp as
  have ci:ContMDiff KNLocalModel STModel ∞ c.symm:=aa.comp bi
  let L:=originalActualSmoothHomeomorphDerivativeEquiv c cs ci z
  have L₀:L.toContinuousLinearMap=mfderiv STModel KNLocalModel c z:=rfl
  let B:E≃L[ℝ]TangentSpace KNLocalModel (c z).val:=L
  have val_s:ContMDiff KNLocalModel KNLocalModel ∞ (Subtype.val:V→KNCarrier):=
    contMDiff_subtype_val (I:=KNLocalModel) (U:=V)
  have B₀:B.toContinuousLinearMap=mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z:=by
    apply ContinuousLinearMap.ext
    intro u
    have D := mfderiv_comp_apply z (val_s.contMDiffAt.mdifferentiableAt (by simp))
      (cs.contMDiffAt.mdifferentiableAt (by simp)) u
    have K := original_actual_open_manifold_subtype_inclusion_owns_identity_mfderiv (I:=KNLocalModel) V (c z)
    change B u=_
    refine ((congrArg (fun W:E→L[ℝ]TangentSpace KNLocalModel (c z)=>W u) L₀).trans ?_)
    exact (congrArg (fun W=>W (mfderiv STModel KNLocalModel c z u)) K).symm.trans D.symm
  have B₁ (u:E) :
      let S:=knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z u)
      KNslots (c z).val (B u)=(S.1.1,S.1.2,S.2) := by
    intro S
    let b₀:=fun x:X=>(b x).val
    have bs₀:ContMDiff STModel KNLocalModel ∞ b₀:=val_s.comp bs
    have bb:=mfderiv_comp_apply z (bs₀.contMDiffAt.mdifferentiableAt (by simp))
      (as.contMDiffAt.mdifferentiableAt (by simp)) u
    have e : B u=mfderiv STModel KNLocalModel b₀ (a z) (mfderiv STModel STModel a z u):=
      (congrArg (fun W:E→L[ℝ]TangentSpace KNLocalModel (c z).val=>W u) B₀).trans bb
    refine (congrArg (KNslots (c z).val) e).trans ?_
    exact kn_actual_published_BL_read_consumes_original_native_five_slots p (a z) (mfderiv STModel STModel a z u)
  refine ⟨B,B₀,B₁,?_⟩
  let R:=‖knActualCartesianSpatialCL z.val‖
  let n:Spatial:=WithLp.ofLp (originalActualEuclideanDirection (knActualCartesianSpatialCL z.val))
  let q:=R⁻¹
  have R₀:0<R:=((sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt z.property)
  have N : (fun i:Ix3=>(c z).val.2.2.val i)=n:=
    (kn_actual_Cartesian_write_reads_time_radius_sphere P z).2.2
  have N₀:spatialDot n n=1:=N ▸ skyDot (c z).val.2.2
  have X₀ (i:Ix4) :
      WithLp.ofLp (knActualCartesianSpatialCL (eAxis i))=knActualSpatialCartesianAxis i:=by
    funext j
    rw [kn_actual_shifted_Cartesian_spatial_projection_is_published]
    rfl
  have X₁ (i:Ix4):axisRead 0 (eAxis i)=(if i=0 then 1 else 0):=by simp [axisRead,eAxis,eq_comm]
  have axes (i:Ix4):KNslots (c z).val (B (eAxis i))=
      let v:=knActualCartesianOrientationSlots q n i
      (v.1.1,v.1.2,v.2):=by
    have S₀ := B₁ (eAxis i)
    have S₁ : knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z (eAxis i))=
        knActualShiftedCartesianBLSlots q n (axisRead 0 (eAxis i)) (WithLp.ofLp (knActualCartesianSpatialCL (eAxis i))):=
      kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z (eAxis i)
    change KNslots (c z).val (B (eAxis i))=_
    rw [S₀,S₁,X₀,X₁]
    rfl
  unfold productOrientation
  simp only [axes,N]
  rw [kn_actual_cartesian_columns_have_true_positive_product_orientation,N₀,mul_one]
  exact sq_pos_of_pos (inv_pos.mpr R₀)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_published_Cartesian_frame_has_exact_slots_and_positive_orientation
