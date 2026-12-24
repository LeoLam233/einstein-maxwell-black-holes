import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_SMOOTH_IMMERSED_CARTESIAN_GRAPH_R6
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ALL_OBSERVATIONS_TEST_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_NATIVE_STATIONARY_CARTESIAN_PRODUCT

/-! The original whole-sphere Boyer–Lindquist exterior itself, with
the same time and shifted Euclidean radius, is one exact smooth
Cartesian chart. The two original rotation axes are not removed. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue MPCenters
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel

def knActualCartesianSpatialCL : E→L[ℝ]SpaceModel :=
  (WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    normMPNativeSpatialProjection

def knActualShiftedFourCartesianOpen (P:Parameters) : Opens E :=
  ⟨{z|outer P-P.M<‖knActualCartesianSpatialCL z‖},
    isOpen_lt continuous_const (continuous_norm.comp knActualCartesianSpatialCL.continuous)⟩

def knActualCartesianWrite (P:Parameters) : KNExteriorCarrier P≃ₜknActualShiftedFourCartesianOpen P := by
  let A:=knActualShiftedCartesianRadialSphereHomeomorph P
  let D:=knActualShiftedFourCartesianOpen P
  let L:=knActualCartesianSpatialCL
  have S (t:ℝ) (x:SpaceModel): L (actualMPAssembleCartesian (t,WithLp.ofLp x))=x:=by
    change WithLp.toLp 2 (normMPNativeSpatialProjection (actualMPAssembleCartesian (t,WithLp.ofLp x)))=x
    rw [(actual_mp_assemble_cartesian_reads_both_true_coordinates (t,WithLp.ofLp x)).2,WithLp.toLp_ofLp]
  let f:=fun x:KNExteriorCarrier P=>(⟨actualMPAssembleCartesian (x.1,WithLp.ofLp (A x.2).val),by
    change outer P-P.M<‖L (actualMPAssembleCartesian (x.1,WithLp.ofLp (A x.2).val))‖
    rw [S]
    exact (A x.2).property⟩:D)
  let y:=fun z:D=>(⟨L z.val,z.property⟩:knActualShiftedCartesianOpen P)
  let g:=fun z:D=>(axisRead 0 z.val,A.symm (y z))
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro z
    change (axisRead 0 (actualMPAssembleCartesian _),A.symm (y (f z)))=z
    refine Prod.ext (actual_mp_assemble_cartesian_reads_both_true_coordinates _).1 ?_
    have E₀:y (f z)=A z.2:=Subtype.ext (S z.1 _)
    rw [E₀,A.symm_apply_apply]
  · intro z
    apply Subtype.ext
    change actualMPAssembleCartesian (axisRead 0 z.val,WithLp.ofLp (A (A.symm (y z))).val)=z.val
    rw [A.apply_symm_apply]
    exact actual_mp_assemble_cartesian_recovers_same_original_point z.val
  · apply Continuous.subtype_mk
    exact actual_mp_assemble_cartesian_is_continuous.comp
      (continuous_fst.prodMk ((WithLp.linearEquiv 2 ℝ Spatial).toContinuousLinearEquiv.continuous.comp
        (continuous_subtype_val.comp (A.continuous.comp continuous_snd))))
  · exact ((axisRead 0).continuous.comp continuous_subtype_val).prodMk
      (A.symm.continuous.comp ((L.continuous.comp continuous_subtype_val).subtype_mk _))

theorem kn_actual_Cartesian_write_reads_time_radius_sphere
    (P:Parameters) (z:knActualShiftedFourCartesianOpen P) :
    let w:=(knActualCartesianWrite P).symm z
    w.1=axisRead 0 z.val∧w.2.1.val=‖knActualCartesianSpatialCL z.val‖+P.M∧
    w.2.2.val=WithLp.ofLp (‖knActualCartesianSpatialCL z.val‖⁻¹ • knActualCartesianSpatialCL z.val) := by
  exact ⟨rfl,rfl,rfl⟩

theorem kn_actual_entire_Cartesian_write_and_inverse_are_smooth (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff STModel STModel ∞ (knActualCartesianWrite P)∧
      ContMDiff STModel STModel ∞ (knActualCartesianWrite P).symm := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let D:=knActualShiftedFourCartesianOpen P
  let A:=knActualCartesianWrite P
  change ContMDiff STModel STModel ∞ A∧ContMDiff STModel STModel ∞ A.symm
  constructor
  · apply (ContMDiff.subtypeVal_comp_iff D A).mp
    let x:=fun p:KNExteriorCarrier P=>(knActualShiftedCartesianRadialSphereHomeomorph P p.2:SpaceModel)
    have R : ContMDiff STModel CutModel ∞ x:=
      (contMDiff_subtype_val (I:=CutModel) (U:=knActualShiftedCartesianOpen P)).comp
        (kn_actual_native_shifted_cartesian_polar_projection_is_smooth P)
    let C:SpaceModel≃L[ℝ]Spatial:=(WithLp.linearEquiv 2 ℝ Spatial).toContinuousLinearEquiv
    have S:ContMDiff STModel (modelWithCornersSelf ℝ Spatial) ∞ (C∘x):=C.contDiff.contMDiff.comp R
    have T:ContMDiff STModel RModel ∞ (fun p:KNExteriorCarrier P=>p.1):=
      kn_actual_native_observations_smooth_in_published_atlas P 0
    have B:ContDiff ℝ ∞ actualMPAssembleCartesian:=by
      let L:ℝ×Spatial→L[ℝ]E :=
        ((ContinuousLinearMap.fst ℝ ℝ Spatial).smulRight (eAxis 0))+
          ∑i:Ix3,((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Spatial)).smulRight (eAxis i.succ)
      have H : actualMPAssembleCartesian=(L:(ℝ×Spatial)→E):=by
        funext z
        simp only [L,actualMPAssembleCartesian,add_apply,ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,sum_apply]
        rfl
      rw [H]
      exact L.contDiff
    exact B.contMDiff.comp (T.prodMk_space S)
  · apply kn_actual_smooth_into_published_atlas_from_exact_observations STModel P _ A.symm.continuous
    let x:=fun z:D=>knActualCartesianSpatialCL z.val
    have p : ContMDiff STModel STModel ∞ (Subtype.val:D→E):=contMDiff_subtype_val (I:=STModel) (U:=D)
    have X : ContMDiff STModel CutModel ∞ x:=knActualCartesianSpatialCL.contDiff.contMDiff.comp p
    have nz (z:D):x z≠0:=norm_pos_iff.mp
      ((sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt z.property)
    have N:ContMDiff STModel RModel ∞ (fun z:D=>‖x z‖):=by
      intro z
      exact ((contDiffAt_norm ℝ (nz z)).contMDiffAt).comp z X.contMDiffAt
    have N₀:ContMDiff STModel CutModel ∞ (fun z:D=>‖x z‖⁻¹ • x z):=
      (N.inv₀ (fun z=>(norm_pos_iff.mpr (nz z)).ne')).smul X
    intro i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun a=>?_ ) j) i
    · exact (axisRead 0).contDiff.contMDiff.comp p
    · exact N.add contMDiff_const
    · let K:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj a
      exact K.contDiff.contMDiff.comp N₀

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualCartesianWrite
#print axioms EMClassification.KNConverse.kn_actual_Cartesian_write_reads_time_radius_sphere
#print axioms EMClassification.KNConverse.kn_actual_entire_Cartesian_write_and_inverse_are_smooth
