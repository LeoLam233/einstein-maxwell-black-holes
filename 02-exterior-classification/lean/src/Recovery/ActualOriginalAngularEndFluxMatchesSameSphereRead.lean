import integration_tod3.RecoveryActualEndFluxLocalizedAwayFromPhysicalMPPoles

/-! Match the endpoints of the transverse homotopy to the actual
registered angular parametrizations: equality of the points at every
pair of angles yields equality of their two tangent columns, hence of
the physical two-form pullback, without identifying an angular map's
unrelated transverse extension. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel

theorem actual_recovery_equal_original_angular_spheres_have_same_two_columns
    (f g : E→E) (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g) (s t : ℝ)
    (same : ∀ θ φ,f (actualAngularParameters θ φ s)=g (actualAngularParameters θ φ t))
    (θ φ : ℝ) :
    let z := actualAngularParameters θ φ s
    let w := actualAngularParameters θ φ t
    fderiv ℝ f z (eAxis 1)=fderiv ℝ g w (eAxis 1) ∧ fderiv ℝ f z (eAxis 2)=fderiv ℝ g w (eAxis 2) := by
  intro z w
  have col (F : E→E) (smooth : ContDiff ℝ ∞ F) (q : E) (i : Ix4) :
      HasDerivAt (fun a:ℝ=>F (q+a • eAxis i)) (fderiv ℝ F q (eAxis i)) 0 := by
    have line : HasDerivAt (fun a:ℝ=>q+a • eAxis i) (eAxis i) 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (eAxis i)).const_add q
    exact (smooth.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have a (v : ℝ) : f (z+v • eAxis 1)=g (w+v • eAxis 1) := by
    rw [(original_actual_angular_parameters_three_axis_shifts θ φ s v).1,
      (original_actual_angular_parameters_three_axis_shifts θ φ t v).1,same]
  have b (v : ℝ) : f (z+v • eAxis 2)=g (w+v • eAxis 2) := by
    rw [(original_actual_angular_parameters_three_axis_shifts θ φ s v).2.1,
      (original_actual_angular_parameters_three_axis_shifts θ φ t v).2.1,same]
  exact ⟨(col f fs z 1).unique ((col g gs w 1).congr_of_eventuallyEq (Eventually.of_forall a)),
    (col f fs z 2).unique ((col g gs w 2).congr_of_eventuallyEq (Eventually.of_forall b))⟩

theorem actual_recovery_equal_original_sphere_parametrizations_keep_true_flux
    (B : Cov2) (f g : E→E) (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g) (s t : ℝ)
    (same : ∀ θ φ,f (actualAngularParameters θ φ s)=g (actualAngularParameters θ φ t)) :
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull g B (actualAngularParameters θ φ t) 1 2) := by
  have e (θ φ : ℝ) := actual_recovery_equal_original_angular_spheres_have_same_two_columns f g fs gs s t same θ φ
  have v (θ φ : ℝ) : actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2=
      actualCoordinatePull g B (actualAngularParameters θ φ t) 1 2 := by
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ fs,
      mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ gs,same,(e θ φ).1,(e θ φ).2]
  exact congrArg (fun H : ℝ→ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,H θ φ) (funext fun θ=>funext (v θ))

theorem actual_recovery_genuine_end_pullback_equals_oriented_model_sphere_flux
    {I : Type*} [Finite I] (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ))
    (near : ∀ θ : C30RDevelopedSphere,‖W (r • θ.val)-r • θ.val‖≤M)
    (far : ∀ i,M+‖P i‖<r)
    (B : Cov2) (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' (range P)ᶜ))
    (alt : ∀ z,actualSingleCoulombSpatialProjection z∉range P→(B z).transpose= -B z)
    (closed : ∀ z,actualSingleCoulombSpatialProjection z∉range P→∀i j k,exteriorDerivative B z i j k=0)
    (endMap : E→E) (endSmooth : ContDiff ℝ ∞ endMap) (s : ℝ)
    (registered : ∀ θ φ,let x := r • angularDirection θ φ
      endMap (actualAngularParameters θ φ s)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x)) :
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull endMap B (actualAngularParameters θ φ s) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
        actualCoordinatePull (actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)) B (actualAngularParameters θ φ 0) 1 2) := by
  let H := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
  let std := actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)
  have hs : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z=>
    (actual_recovery_clock_varying_MP_is_smooth_over_sphere τ W r T S z).comp z
      (actual_recovery_angular_cylinder_smooth r).contDiffAt
  have st := original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const
  have start (θ φ : ℝ) : H (actualAngularParameters θ φ 0)=std (actualAngularParameters θ φ 0) := by
    change actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ 0))=_
    rw [actual_recovery_clock_varying_MP_tube_true_position]
    simp [std,actualSphereHomotopyWrittenMap,actualAngularParameters]
  have finish (θ φ : ℝ) : endMap (actualAngularParameters θ φ s)=H (actualAngularParameters θ φ 1) := by
    rw [registered]
    change _=actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ 1))
    rw [actual_recovery_clock_varying_MP_tube_true_position]
    simp
  exact (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B endMap H endSmooth hs s 1 finish).trans
    ((actual_recovery_selected_original_clock_sphere_flux_with_singular_centers P τ W r M r0 m0 T S near far B Bs alt closed).trans
      (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B H std hs st 0 0 start))

#print axioms actual_recovery_equal_original_angular_spheres_have_same_two_columns
#print axioms actual_recovery_equal_original_sphere_parametrizations_keep_true_flux
#print axioms actual_recovery_genuine_end_pullback_equals_oriented_model_sphere_flux
end
end EMClassification.Tod3.Recovery
