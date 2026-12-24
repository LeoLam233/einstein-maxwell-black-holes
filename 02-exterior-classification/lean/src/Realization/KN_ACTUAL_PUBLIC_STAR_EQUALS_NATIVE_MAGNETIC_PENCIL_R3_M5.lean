
import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_FULL_CARTESIAN_POSITIVE_FRAME_R3
import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_IN_ANY_POSITIVE_FRAME_R6
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_HODGE_GLOBAL_EVEN_AT_POLES_R4_M4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_UNIT_ELECTRIC_AND_METRIC_ARE_PUBLISHED

/-! The public electric model's chosen positive-frame Hodge
definition agrees with the exact magnetic tensor on the very
same real whole-sphere spacetime. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue Tod4
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_native_Cartesian_full_public_metric_electric_and_star_point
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
    ∀(z:U) (u v:E),
      let x:KNCarrier:=(c z).val
      let D:=mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z
      let y:p.Point:=KNchartPoint p (c z).property
      let g:=knActualCompactWrittenMetric P
      let F:=fun qe qm=>knActualCartesianWrittenFaraday P qe qm
      p.metric y (KNslots x (D u)) (KNslots x (D v))=chartB g z.val u v∧
      p.unitElectricRaw y (KNslots x (D u)) (KNslots x (D v))=chartB (F 1 0) z.val u v∧
      KNPointStar p x (D u) (D v)=chartB (F 0 1) z.val u v := by
  intro P X U V a b c
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(z:U) (u v:E),_
  intro z u v x D y g F
  let M:=ℝ×ℝ×EuclideanSpace ℝ (Fin 2)
  obtain ⟨B,BD,Slots,Pos⟩:=kn_actual_published_Cartesian_frame_has_exact_slots_and_positive_orientation p z
  change B.toContinuousLinearMap=D at BD
  have dr : knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹)≠0:=
    (kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P z).ne'
  have G₀ (u v:E):p.metric y (KNslots x (B u)) (KNslots x (B v))=chartB g z.val u v:=by
    have Q := kn_actual_native_BL_bilinear_is_exact_public_metric p y
      (knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z u))
      (knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z v))
    have Z := kn_actual_compact_cartesian_written_metric_reads_native_pull P z dr u v
    rw [Slots u,Slots v]
    exact Q.symm.trans Z
  have F₀ (u v:E):p.unitElectricRaw y (KNslots x (B u)) (KNslots x (B v))=chartB (F 1 0) z.val u v:=by
    have Q := kn_actual_native_unit_Electric_is_exact_public_raw_form p y
      (knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z u))
      (knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z v))
    have Z := kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P 1 0 z u v
    rw [Slots u,Slots v]
    rw [kn_actual_native_BL_Faraday_exact_same_g_differentials] at Z
    let k (u:E):KNModelVelocity:=knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z u)
    change (1:ℝ)*knNativeElectricPencil P.spin (a z).2.1.val (a z).2.2.val (k u) (k v) +
      (0:ℝ)*knNativeMagneticPencil P.spin (a z).2.1.val (a z).2.2.val (k u) (k v) = _ at Z
    rw [one_mul,zero_mul,add_zero] at Z
    exact Q.symm.trans Z
  let C : M→L[ℝ]E:=B.symm.toContinuousLinearMap
  let pull (A:Cov2):M→L[ℝ]M→L[ℝ]ℝ:=
    ((ContinuousLinearMap.compL ℝ M E ℝ).flip C).comp ((chartB A z.val).comp C)
  have pg (a b:M):pull g a b=p.metric y (KNslots x a) (KNslots x b):=by
    change chartB g z.val (B.symm a) (B.symm b)=_
    simpa only [B.apply_symm_apply] using (G₀ (B.symm a) (B.symm b)).symm
  have pf (a b:M):pull (F 1 0) a b=p.unitElectricRaw y (KNslots x a) (KNslots x b):=by
    change chartB (F 1 0) z.val (B.symm a) (B.symm b)=_
    simpa only [B.apply_symm_apply] using (F₀ (B.symm a) (B.symm b)).symm
  have matrix (A:Cov2):knActualPublicFrameMatrix x (pull A) B=A z.val:=by
    ext i j
    change chartB A z.val (B.symm (B (eAxis i))) (B.symm (B (eAxis j)))=_
    rw [B.symm_apply_apply,B.symm_apply_apply,chartB_axes]
  have E₀ : (knActualPublicFrameMatrix x (pull g) B).det<0:=
    (matrix g).symm ▸ kn_actual_same_Cartesian_written_metric_true_det_negative P z
  have S : KNPointStar p x (B u) (B v)=chartB (F 0 1) z.val u v:=by
    have hdual : physicalPointDual (g z.val) ((F 1 0) z.val) 1=(F 0 1) z.val:=by
      simpa only [neg_zero] using (kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere P 1 0 z)
    have dm := (congrArg₂ (fun a b:FourMatrix=>physicalPointDual a b 1) (matrix g) (matrix (F 1 0))).trans hdual
    rw [kn_actual_public_KNPointStar_reads_any_same_positive_physical_frame
      p x (c z).property (pull g) (pull (F 1 0)) pg pf B Pos E₀,dm,
      B.symm_apply_apply,B.symm_apply_apply,chartB_eval]
    simp only [matrixBilinear,mul_assoc]
  have W (u:E):B u=D u:=congrArg (fun L:E→L[ℝ]M=>L u) BD
  rw [←W u,←W v]
  exact ⟨G₀ u v,F₀ u v,S⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_Cartesian_full_public_metric_electric_and_star_point
