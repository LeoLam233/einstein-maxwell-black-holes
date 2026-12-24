import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_ROUND_SPHERE_SAME_MANIFOLD_R2
import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_OBSERVABLES

/-! The original native BL exterior covers exactly the entire public
KN model, in its own fixed open region and its canonical sphere atlas. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1770000
local notation "E" => SpaceTimeModel

def knActualPublishedKNOpen (P:KNParameters) : Opens KNCarrier :=
  ⟨KNregion P,isOpen_lt continuous_const (continuous_fst.comp continuous_snd)⟩

def knActualPublishedBLRead (P:KNParameters) :
    KNExteriorCarrier P.toPhysicalConverse≃ₜknActualPublishedKNOpen P := by
  let A:=knActualNativeSphereHomeomorph
  let D:=knActualPublishedKNOpen P
  let K:=P.toPhysicalConverse
  refine
    { toFun:=fun y=>⟨(y.1,y.2.1.val,A y.2.2),by
      change P.outerRadius<y.2.1.val
      rw [←P.actual_converse_has_published_root]
      exact y.2.1.property⟩
      invFun:=fun z=>(z.val.1,⟨z.val.2.1,by
        rw [P.actual_converse_has_published_root]
        exact z.property⟩,A.symm z.val.2.2)
      left_inv:=?_
      right_inv:=?_
      continuous_toFun:=?_
      continuous_invFun:=?_ }
  · intro x
    exact Prod.ext rfl (Prod.ext (Subtype.ext rfl) (A.symm_apply_apply x.2.2))
  · intro y
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (A.apply_symm_apply y.val.2.2)))
  · apply Continuous.subtype_mk
    exact continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (A.continuous.comp (continuous_snd.comp continuous_snd)))
  · change Continuous (fun z:D=>(z.val.1,
      (⟨z.val.2.1,by
        rw [P.actual_converse_has_published_root]
        exact z.property⟩:Ioi (outer K)),A.symm z.val.2.2))
    exact (continuous_fst.comp continuous_subtype_val).prodMk (((continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
      (A.symm.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

theorem kn_actual_published_open_read_are_smooth_actual_inverse (P:KNParameters) :
    let K:=P.toPhysicalConverse
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier K):=knActualExteriorProductCharts K
    let _ : ChartedSpace E (KNExteriorCarrier K):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff STModel KNLocalModel ∞ (knActualPublishedBLRead P)∧
      ContMDiff KNLocalModel STModel ∞ (knActualPublishedBLRead P).symm := by
  intro K
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier K):=knActualExteriorProductCharts K
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNExteriorCarrier K):=
    kn_actual_exterior_carrier_manifold K
  let _ : ChartedSpace E (KNExteriorCarrier K):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : ChartedSpace ℝ (Ioi (outer K)):=TopologicalSpace.Opens.instChartedSpace (knExteriorOpenRadial K)
  let _ : ChartedSpace (ModelProd ℝ (ℝ×ℝ)) (Ioi (outer K)×KNUnitDirection):=
    prodChartedSpace ℝ (Ioi (outer K)) (ℝ×ℝ) KNUnitDirection
  let A:=knActualPublishedBLRead P
  let D:=knActualPublishedKNOpen P
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  have eq : I=RModel.prod (RModel.prod KNActualSphereModel):=by
    simp only [I,KNActualSphereModel,modelWithCornersSelf_prod]
  change ContMDiff STModel KNLocalModel ∞ A∧ContMDiff KNLocalModel STModel ∞ A.symm
  constructor
  · apply (ContMDiff.subtypeVal_comp_iff D A).mp
    have t : ContMDiff I RModel ∞ (fun p:KNExteriorCarrier K=>p.1):=by rw [eq]; exact contMDiff_fst
    have r : ContMDiff I RModel ∞ (fun p:KNExteriorCarrier K=>p.2.1.val):=by
      rw [eq]
      exact (contMDiff_subtype_val (I:=RModel) (U:=knExteriorOpenRadial K)).comp
        (contMDiff_fst.comp contMDiff_snd)
    have n : ContMDiff I KNActualSphereModel ∞ (fun p:KNExteriorCarrier K=>p.2.2):=by
      rw [eq]
      exact contMDiff_snd.comp contMDiff_snd
    have q := kn_actual_native_to_published_sky_same_smooth_both_ways.1.comp n
    exact (t.prodMk (r.prodMk q)).comp
      (actualLinearReceiving_same_point_smooth_both_ways knProductToPublishedModel).2
  · have p : ContMDiff KNLocalModel KNLocalModel ∞ (Subtype.val:D→KNCarrier):=
      contMDiff_subtype_val (I:=KNLocalModel) (U:=D)
    have t : ContMDiff KNLocalModel RModel ∞ (fun z:D=>z.val.1):=contMDiff_fst.comp p
    let r:=fun z:D=>(⟨z.val.2.1,by
        rw [P.actual_converse_has_published_root]
        exact z.property⟩:Ioi (outer K))
    have rs : ContMDiff KNLocalModel RModel ∞ r:=
      (ContMDiff.subtypeVal_comp_iff (knExteriorOpenRadial K) r).mp
        (contMDiff_fst.comp (contMDiff_snd.comp p))
    have n : ContMDiff KNLocalModel _ ∞ (fun z:D=>z.val.2.2):=
      contMDiff_snd.comp (contMDiff_snd.comp p)
    have d := kn_actual_native_to_published_sky_same_smooth_both_ways.2.comp n
    have S : ContMDiff KNLocalModel I ∞ A.symm:=by
      rw [eq]
      exact t.prodMk (rs.prodMk d)
    exact (actualLinearReceiving_same_point_smooth_both_ways knProductToPublishedModel).1.comp S

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualPublishedBLRead
#print axioms EMClassification.KNConverse.kn_actual_published_open_read_are_smooth_actual_inverse
