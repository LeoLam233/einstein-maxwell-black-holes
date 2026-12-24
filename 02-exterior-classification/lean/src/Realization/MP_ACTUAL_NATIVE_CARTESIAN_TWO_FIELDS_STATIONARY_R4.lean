import TOD2_REALIZATION_MP_ACTUAL_SAME_NATIVE_TIME_ACTION_ON_OVERLAP_R3
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5

/-! Native MP affine time translation acts by the true identical
tangent map in the Cartesian chart and preserves the same g and F. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1270000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_cartesian_time_translation_has_true_identity_derivative
    (P:MPCenters k) (t:ℝ) (x:P.actualMPExteriorOpen) (u:TVec x) :
    (show E from mfderiv STModel STModel (P.mpActualNativeCartesianTimeTranslation t) x u)=u := by
  let U:=P.actualMPExteriorOpen
  let f:=P.mpActualNativeCartesianTimeTranslation t
  let F:=fun y:E=>t • eAxis 0+y
  let p:=Subtype.val (p:=fun y:E=>y∈U)
  have d (x:U):MDifferentiableAt STModel STModel p x :=
    (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=U)).contMDiffAt.mdifferentiableAt (by simp)
  have cs : ContMDiff STModel STModel ∞ f :=
    P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have dF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) x.val :=
    (hasFDerivAt_id x.val).const_add _
  have EQ : p∘f=F∘p :=rfl
  have L := congrArg (fun a:U→E=>(show E from mfderiv STModel STModel a x u)) EQ
  have h := mfderiv_comp_apply x (d (f x)) (cs.contMDiffAt.mdifferentiableAt (by simp)) u
  have h' := mfderiv_comp_apply x (dF.differentiableAt.mdifferentiableAt) (d x) u
  have lp (x:U) (w:TVec x) : (show E from mfderiv STModel STModel p x w)=w :=
    actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U x w
  have J : (show E→L[ℝ]E from mfderiv STModel STModel F x.val)=ContinuousLinearMap.id ℝ E :=
    (mfderiv_eq_fderiv).trans dF.fderiv
  change (show E from mfderiv STModel STModel (p∘f) x u)=_ at h
  change (show E from mfderiv STModel STModel (F∘p) x u)=_ at h'
  have h0 : (show E from mfderiv STModel STModel f x u)=
      (show E from mfderiv STModel STModel p (f x) (mfderiv STModel STModel f x u)) := (lp (f x) _).symm
  have h1 : (show E from mfderiv STModel STModel (p ∘ f) x u)=
      (show E from mfderiv STModel STModel p (f x) (mfderiv STModel STModel f x u)) := h
  have h2 : (show E from mfderiv STModel STModel (F ∘ p) x u)=
      (show E from mfderiv STModel STModel F x.val (mfderiv STModel STModel p x u)) := h'
  have h3 : (show E from mfderiv STModel STModel F x.val (mfderiv STModel STModel p x u))=u := by
    change (mfderiv STModel STModel F x.val:E→L[ℝ]E)
      (show E from mfderiv STModel STModel p x u)=u
    exact (congrArg (fun L:E→L[ℝ]E=>L (mfderiv STModel STModel p x u)) J).trans (lp x u)
  exact h0.trans (h1.symm.trans (L.trans (h2.trans h3)))

theorem mp_actual_cartesian_original_two_fields_are_stationary
    (P:MPCenters k) (t:ℝ) (x:P.actualMPExteriorOpen) (u v:TVec x) :
    let f:=P.mpActualNativeCartesianTimeTranslation t
    let g:=P.actualMPManifoldExteriorMetric
    let F:=P.actualMPManifoldExteriorFaraday
    let J:=mfderiv STModel STModel f x
    g (f x) (J u) (J v)=g x u v∧F (f x) (J u) (J v)=F x u v := by
  intro f g F J
  have D (a:TVec x) : (show E from J a)=a :=
    P.mp_actual_cartesian_time_translation_has_true_identity_derivative t x a
  have Y := (P.mp_actual_original_Cartesian_time_shift_native_read t x).2
  let z:=fun p:P.actualMPExteriorOpen=>
    (⟨normMPNativeSpatialProjection p.val,P.actual_mp_exterior_in_original_spatial_model p⟩:P.Exterior)
  have Z : z (f x)=z x:=Subtype.ext Y
  have ug : (show E from J u)=u:=D u
  have vg : (show E from J v)=v:=D v
  have gread (x:P.actualMPExteriorOpen) (a b:E) :
      g x a b=P.metric (axisRead 0 x.val,z x) (axisRead 0 a,normMPNativeSpatialProjection a)
        (axisRead 0 b,normMPNativeSpatialProjection b) :=
    P.actual_mp_manifold_ext_metric_bilinear x a b
  have fread (x:P.actualMPExteriorOpen) (a b:E) :
      F x a b=P.maxwell (z x) (axisRead 0 a,normMPNativeSpatialProjection a)
        (axisRead 0 b,normMPNativeSpatialProjection b) :=
    P.actual_mp_cartesian_original_Faraday_bilinear x a b
  let a:=(axisRead 0 u,normMPNativeSpatialProjection u)
  let b:=(axisRead 0 v,normMPNativeSpatialProjection v)
  have dG := congrArg₂ (fun a b:E=>g (f x) a b) ug vg
  have dF := congrArg₂ (fun a b:E=>F (f x) a b) ug vg
  have GG : P.metric (axisRead 0 (f x).val,z (f x)) a b=P.metric (axisRead 0 x.val,z x) a b := by
    rw [Z]
    rfl
  have FF : P.maxwell (z (f x)) a b=P.maxwell (z x) a b := congrArg (fun y=>P.maxwell y a b) Z
  exact ⟨dG.trans ((gread (f x) u v).trans (GG.trans (gread x u v).symm)),
    dF.trans ((fread (f x) u v).trans (FF.trans (fread x u v).symm))⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_cartesian_time_translation_has_true_identity_derivative
#print axioms EMClassification.MPCenters.mp_actual_cartesian_original_two_fields_are_stationary
