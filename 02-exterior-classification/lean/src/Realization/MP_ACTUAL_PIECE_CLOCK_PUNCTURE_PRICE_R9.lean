import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_SMOOTH_SIGNATURE_R8
import TOD2_REALIZATION_MP_ACTUAL_COMPACT_EXTERIOR_SLAB_R3
import TOD2_REALIZATION_ACTUAL_CAUSAL_WORD_TELESCOPES_SLAB_OBSERVABLES

/-! The compactness estimates apply to each actual differentiable
manifold piece, using its exact Cartesian time and spatial
derivatives. Inverse-distance prices telescope through real joins. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Metric ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem actual_mp_manifold_causal_velocity_prices (P:MPCenters k)
    (x:P.actualMPExteriorOpen) (w:TVec x)
    (C:FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x w) :
    let t:=axisRead 0 w
    let v:=normMPNativeSpatialProjection w
    let y:=normMPNativeSpatialProjection x.val
    0<t ∧ ‖v‖≤t ∧ ∀i:Fin k,
      |-(spatialDot (y-P.center i) v/(mpActualAmbientRadius (P.center i) y)^3)|≤
        (1/(P.mass i)^2)*t := by
  intro t v y
  have C₀ := C.1
  have C₁ := C.2
  have e : axisRead 0 (P.actualMPManifoldExteriorObserver x)=1 := by
    simp [actualMPManifoldExteriorObserver,axisRead,eAxis]
  have f : normMPNativeSpatialProjection (P.actualMPManifoldExteriorObserver x)=0 :=
    (norm_MP_native_spatial_projection_axes 0).1
  rw [P.actual_mp_manifold_ext_metric_bilinear] at C₀
  rw [P.actual_mp_manifold_ext_metric_bilinear,e,f] at C₁
  exact norm_MP_real_causal_clock_speed_without_reparametrization P (fun _:ℝ=>y) 0
    (axisRead 0 x.val) t v (P.actual_mp_exterior_in_original_spatial_model x) C₀ C₁

theorem actual_mp_manifold_curve_cartesian_velocity (P:MPCenters k)
    (c:ℝ→P.actualMPExteriorOpen) (s:ℝ) (D:MDifferentiableAt RModel STModel c s) :
    HasDerivAt (fun y=>(c y).val) (velocity c s) s := by
  have H : MDifferentiableAt STModel STModel (Subtype.val:P.actualMPExteriorOpen→E) (c s) :=
    (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=P.actualMPExteriorOpen)).contMDiffAt.mdifferentiableAt (by simp)
  have R := (mdifferentiableAt_iff_differentiableAt.mp (H.comp s D)).hasFDerivAt.hasDerivAt
  rw [←mfderiv_eq_fderiv,mfderiv_comp s H D] at R
  apply R.congr_deriv
  exact actual_euclidean_open_subtype_inclusion_derivative_is_true_identity P.actualMPExteriorOpen (c s) (velocity c s)

theorem actual_mp_manifold_same_piece_pays_clock_and_inverse_radii (P:MPCenters k)
    (D:Set P.actualMPExteriorOpen) (a b:D)
    (C:CausalPieceIn P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D a b) :
    let T:=fun x:D=>axisRead 0 x.val.val
    let Y:=fun x:D=>normMPNativeSpatialProjection x.val.val
    T a≤T b ∧ ‖Y b-Y a‖≤T b-T a ∧
    ∀i:Fin k,
      (mpActualAmbientRadius (P.center i) (Y b))⁻¹-
        (mpActualAmbientRadius (P.center i) (Y a))⁻¹≤(1/(P.mass i)^2)*(T b-T a) := by
  intro t y
  obtain ⟨c,ca,cb,_,C0,C1⟩:=C
  let T:=fun s:ℝ=>axisRead 0 (c s).val
  let Y:=fun s:ℝ=>normMPNativeSpatialProjection (c s).val
  let dT:=fun s:ℝ=>axisRead 0 (velocity c s)
  let dY:=fun s:ℝ=>normMPNativeSpatialProjection (velocity c s)
  have cont : ContinuousOn (fun s=>(c s).val) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn C0
  have tC : ContinuousOn T (Icc 0 1) :=
    (axisRead 0).continuous.comp_continuousOn cont
  have yC : ContinuousOn Y (Icc 0 1) :=
    normMPNativeSpatialProjection.continuous.comp_continuousOn cont
  have d (s:ℝ) (h:s∈Ioo 0 1) :=
    P.actual_mp_manifold_curve_cartesian_velocity c s (C1 s h).1
  have td (s:ℝ) (h:s∈Ioo 0 1) : HasDerivAt T (dT s) s :=
    (axisRead 0).hasFDerivAt.comp_hasDerivAt s (d s h)
  have yd (s:ℝ) (h:s∈Ioo 0 1) : HasDerivAt Y (dY s) s :=
    normMPNativeSpatialProjection.hasFDerivAt.comp_hasDerivAt s (d s h)
  have price (s:ℝ) (h:s∈Ioo 0 1) :=
    P.actual_mp_manifold_causal_velocity_prices (c s) (velocity c s) (C1 s h).2
  have tm : MonotoneOn T (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) tC
    · rw [interior_Icc]
      exact fun s S=>(td s S).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s S
      rw [(td s S).deriv]
      exact (price s S).1.le
  have dt : T 0≤T 1:=tm ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  have dy : ‖Y 1-Y 0‖≤T 1-T 0 :=
    norm_MP_actual_spatial_clock_derivative_budget Y dY T dT 0 1 yC tC yd td
      (fun s S=>(price s S).2.1) zero_le_one
  have h (i:Fin k) :
      let f:=fun s=>(mpActualAmbientRadius (P.center i) (Y s))⁻¹
      f 1-f 0≤(1/(P.mass i)^2)*(T 1-T 0) := by
    intro f
    have hs (s:ℝ) : Y s≠P.center i:=P.actual_mp_exterior_in_original_spatial_model (c s) i
    have hC : ContinuousOn f (Icc 0 1) := by
      intro s S
      have h := norm_MP_actual_ambient_radius_smooth_away (P.center i) (Y s) (hs s)
      exact (h.1.continuousAt.comp_continuousWithinAt (yC s S)).inv₀ h.2.ne'
    let v:=fun s=> -(spatialDot (Y s-P.center i) (dY s)/(mpActualAmbientRadius (P.center i) (Y s))^3)
    have hD (s:ℝ) (S:s∈Ioo 0 1) : HasDerivAt f (v s) s :=
      norm_MP_true_inverse_radius_hasDerivAt Y s (dY s) (P.center i) (yd s S) (hs s)
    apply (abs_le.mp (norm_MP_actual_scalar_clock_derivative_budget f T v dT 0 1
      (1/(P.mass i)^2) hC tC hD td (fun s S=>(price s S).2.2 i) zero_le_one)).2
  dsimp only [T,Y] at dt dy h
  rw [ca,cb] at dt dy h
  exact ⟨dt,dy,h⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_manifold_causal_velocity_prices
#print axioms EMClassification.MPCenters.actual_mp_manifold_curve_cartesian_velocity
#print axioms EMClassification.MPCenters.actual_mp_manifold_same_piece_pays_clock_and_inverse_radii
