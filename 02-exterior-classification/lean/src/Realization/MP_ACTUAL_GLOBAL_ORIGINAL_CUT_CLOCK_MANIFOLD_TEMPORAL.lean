import TOD2_REALIZATION_MP_ACTUAL_FINITE_CLOCK_PHYSICAL_DERIVATIVE_AND_TEMPORAL_R2
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4

/-! The real exterior cut clock has positive manifold differential
on every actual future-causal tangent. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace ConverseGlue KNConverse
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1180000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem OriginalMPFiniteCutData.nativeClock_temporal_on_actual_exterior
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (x:P.actualMPExteriorOpen) (u:TVec x)
    (L:FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x u) :
    0<(show ℝ from mfderiv STModel RModel (D.nativeClock P B) x u) := by
  let U:=P.actualMPExteriorOpen
  obtain ⟨γ,γ0,C,H⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
  let p : U→E:=Subtype.val
  have Dm : MDifferentiableAt STModel STModel p (γ 0):=
    (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=U)).contMDiffAt.mdifferentiableAt (by simp)
  have Q := (mdifferentiableAt_iff_differentiableAt.mp (Dm.comp 0 C)).hasFDerivAt.hasDerivAt
  have g' : HasDerivAt (p∘γ) (show E from u) 0 := by
    apply Q.congr_deriv
    rw [←mfderiv_eq_fderiv]
    have A:=mfderiv_comp_apply (0:ℝ) Dm C (1:ℝ)
    have h:=actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U (γ 0)
      (mfderiv RModel STModel γ 0 (1:ℝ))
    exact A.trans (h.trans H)
  let a:=axisRead 0 u
  let v:=normMPNativeSpatialProjection u
  have da : HasDerivAt (fun s=>axisRead 0 (γ s).val) a 0 :=
    (axisRead 0).hasFDerivAt.comp_hasDerivAt 0 g'
  have dv : HasDerivAt (fun s=>normMPNativeSpatialProjection (γ s).val) v 0 :=
    normMPNativeSpatialProjection.hasFDerivAt.comp_hasDerivAt 0 g'
  have fd := D.nativeClock_true_derivative P B γ 0 a v da dv
  have J : MDifferentiableAt STModel RModel (D.nativeClock P B) (γ 0) :=
    (D.nativeClock_smooth P B).contMDiffAt.mdifferentiableAt (by simp)
  have A := actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve
    γ (D.nativeClock P B) C J
  have E' := A.unique fd
  have J₀ : (show ℝ from mfderiv STModel RModel (D.nativeClock P B) (γ 0)
      (mfderiv RModel STModel γ 0 (1:ℝ)))=
      (show ℝ from mfderiv STModel RModel (D.nativeClock P B) x u) :=
    congrArg₂ (fun (z:U) (w:E)=>(show ℝ from mfderiv STModel RModel (D.nativeClock P B) z w)) γ0 H
  let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
  have R := P.actual_mp_manifold_ext_metric_bilinear x u u
  have R' := P.actual_mp_manifold_ext_metric_bilinear x u (P.actualMPManifoldExteriorObserver x)
  have Z : axisRead 0 (P.actualMPManifoldExteriorObserver x)=1:=by simp [actualMPManifoldExteriorObserver,axisRead,eAxis]
  have V : normMPNativeSpatialProjection (P.actualMPManifoldExteriorObserver x)=0:=
    (norm_MP_native_spatial_projection_axes 0).1
  change P.actualMPManifoldExteriorMetric x u (P.actualMPManifoldExteriorObserver x)=_ at R'
  rw [Z,V] at R'
  have P0 := D.nativeClock_strict_rate_on_actual_future P B x a v
    (R.symm.trans_le L.1) (R'.symm.trans_lt L.2)
  let q:=fun z:U=>a+∑i:Fin k,D.slope P B i (P.mpActualOriginalExteriorRadius i z)*
    (spatialDot (normMPNativeSpatialProjection z.val-P.center i) v/P.mpActualOriginalExteriorRadius i z)
  have E₀ : (show ℝ from mfderiv STModel RModel (D.nativeClock P B) x u)=q x :=
    J₀.symm.trans (E'.trans (congrArg q γ0))
  exact E₀.symm ▸ P0

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_temporal_on_actual_exterior
