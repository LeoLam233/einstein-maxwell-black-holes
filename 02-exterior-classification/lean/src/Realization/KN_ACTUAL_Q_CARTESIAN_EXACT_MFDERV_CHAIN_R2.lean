
import TOD2_REALIZATION_KN_ACTUAL_Q_CARTESIAN_TRUE_WRITTEN_MAP_R7
import TOD2_REALIZATION_ACTUAL_GLOBAL_SMOOTH_HOMEOMORPH_TRANSPORT_EQUIV_R2

/-! The real Q-to-Cartesian derivative is the parameter change of
the single physical native exterior and its whole Cartesian inverse. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_Q_writing_has_same_native_derivative_via_Cartesian
    (P:Parameters) :
    let U:=knExteriorOpenRadial P
    let X:=KNExteriorCarrier P
    let _C:=knActualShiftedFourCartesianOpen P
    let D:=knActualNativeQRoom U
    let p:=knActualNativeQProductMap U
    let a:=(knActualCartesianWrite P).symm
    let c:=knActualCartesianWrite P∘p
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(x:D) (v:E),
      (mfderiv STModel STModel p x v:E)=
        (mfderiv STModel STModel a (c x) (fderiv ℝ (knActualQToShiftedCartesian P) x.val v):E) := by
  intro U X C D p a c
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(x:D) (v:E),_
  intro x v
  have ps:ContMDiff STModel STModel ∞ p:=kn_actual_Q_into_true_native_atlas_is_smooth U
  have as:ContMDiff STModel STModel ∞ a:=(kn_actual_entire_Cartesian_write_and_inverse_are_smooth P).2
  have cs:ContMDiff STModel STModel ∞ c:=
    (kn_actual_entire_Cartesian_write_and_inverse_are_smooth P).1.comp ps
  let b:=knActualQToShiftedCartesian P
  have eq : (Subtype.val:C→E)∘c=b∘(Subtype.val:D→E):=
    funext (kn_actual_q_to_shifted_cartesian_same_write P)
  have dEq := congrArg (fun f:D→E=>(mfderiv STModel STModel f x v:E)) eq
  have inC:ContMDiff STModel STModel ∞ (Subtype.val:C→E):=contMDiff_subtype_val (I:=STModel) (U:=C)
  have inD:ContMDiff STModel STModel ∞ (Subtype.val:D→E):=contMDiff_subtype_val (I:=STModel) (U:=D)
  have bD:DifferentiableAt ℝ b x.val:=
    (kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole P x.val x.property.2).differentiableAt (by simp)
  have dc : (mfderiv STModel STModel c x v:E)=fderiv ℝ b x.val v:=by
    have l:=mfderiv_comp_apply x (inC.contMDiffAt.mdifferentiableAt (by simp))
      (cs.contMDiffAt.mdifferentiableAt (by simp)) v
    have r:=mfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr bD)
      (inD.contMDiffAt.mdifferentiableAt (by simp)) v
    have L := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity C (c x)
      (mfderiv STModel STModel c x v)
    have R := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity D x v
    refine (l.trans L).symm.trans (dEq.trans (r.trans ?_))
    exact (congrArg (fun w:E=>(mfderiv STModel STModel b x.val w:E)) R).trans
      (congrArg (fun K:E→L[ℝ]E=>K v) mfderiv_eq_fderiv)
  have P₀:p=a∘c:=funext (fun y=>((knActualCartesianWrite P).symm_apply_apply (p y)).symm)
  have aa:=mfderiv_comp_apply x (as.contMDiffAt.mdifferentiableAt (by simp))
    (cs.contMDiffAt.mdifferentiableAt (by simp)) v
  exact (congrArg (fun f:D→X=>(mfderiv STModel STModel f x v:E)) P₀).trans
    (aa.trans (congrArg (fun w:E=>(mfderiv STModel STModel a (c x) w:E)) dc))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_Q_writing_has_same_native_derivative_via_Cartesian
