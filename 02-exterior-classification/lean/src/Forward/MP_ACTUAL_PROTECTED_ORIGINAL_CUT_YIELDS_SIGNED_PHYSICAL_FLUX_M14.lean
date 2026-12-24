import TOD2_FORWARD_MP_ACTUAL_POSITIVE_ORIENTED_ORIGINAL_SPHERE_TRANSFERS_TO_TOTAL_CHARGE_M14
import TOD2_FORWARD_MP_ACTUAL_CLOSED_SIGNED_MODEL_PENCIL_ON_SAME_MARKED_DOMAIN_M10
import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_ORIENTATION_COCYCLE
import integration_tod3.RecoveryActualPoleFreeWorldtubeReadsOriginalModelFlux

/-! A true chosen-end cut of an arbitrary matched exterior.  All
derivatives and flux integrals refer to the same physical chart;
the intervening clock may vary with both angles and a finite positive
boost need not be close to the identity. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology MeasureTheory ConverseGlue Tod3.Recovery Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_any_registered_protected_original_cut_reads_the_model_pencil
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P))
    (B:MetricField M) (a b:ℝ)
    (read:∀z∈MPregion P,∀u v:E,B (C.invFun z) (mfderiv STModel STModel C.invFun z u)
      (mfderiv STModel STModel C.invFun z v)=chartB (P.actualMPMarkedPencil a b) z u v)
    (r:ℝ) (r0:0<r) (rH:H.R<r) (far:∀ i,‖P.mpActualEuclideanCenter i‖<r)
    (τ:SpaceModel→ℝ) (W:SpaceModel→SpaceModel)
    (T:∀ t φ,ContDiffAt ℝ ∞ τ (r • angularDirection t φ))
    (S₀:∀ t φ,ContDiffAt ℝ ∞ W (r • angularDirection t φ))
    (K:Set SpaceModel) (ck:IsCompact K) (avoid:K⊆(range P.mpActualEuclideanCenter)ᶜ)
    (sweep:∀ t φ (s:unitInterval),let x:=r • angularDirection t φ
      x+(s:ℝ) • (W x-x)∈K)
    (registered:∀ t φ,let x:=r • angularDirection t φ
      C.toFun (H.selectedEnd.ι x)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x)) :
    coordinateSphereFlux B H.selectedEnd.ι r=(∑i,P.mass i)*b := by
  let f:=actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
  have fs:ContDiff ℝ ∞ f:=contDiff_iff_contDiffAt.mpr fun z=>
    (actual_recovery_clock_varying_MP_is_smooth_over_sphere τ W r T S₀ z).comp z
      (actual_recovery_angular_cylinder_smooth r).contDiffAt
  have atEnd (t φ:ℝ):
      let x:=r • angularDirection t φ
      f (actualAngularParameters t φ 1)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x) := by
    intro x
    change actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters t φ 1))=_
    rw [actual_recovery_clock_varying_MP_tube_true_position]
    simp [x]
  have physical (t φ:ℝ):H.selectedEnd.ι (r • angularDirection t φ)∈H.outside:=by
    let q:H.FarLabel:=⟨r • angularDirection t φ,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one]
      exact rH⟩
    change H.selectedEnd.ι q.val∈H.outside
    rw [←H.actualTailCut_val q]
    exact (H.actualTailCut q).val.property
  have equals (t φ:ℝ):f (actualAngularParameters t φ 1)=C.toFun (H.selectedEnd.ι (r • angularDirection t φ)):=
    (atEnd t φ).trans (registered t φ).symm
  have inside (t φ:ℝ):f (actualAngularParameters t φ 1)∈MPregion P:=
    (equals t φ).symm ▸ C.mapsTo (physical t φ)
  have marked (t φ:ℝ):H.selectedEnd.ι (r • angularDirection t φ)=C.invFun (f (actualAngularParameters t φ 1)):=by
    rw [equals,C.left_inv (physical t φ)]
  obtain ⟨Bs,skew⟩:=P.mp_actual_marked_pencil_regular_and_skew_on_its_punctured_open a b
  apply P.mp_actual_positive_orientation_transfers_the_literal_end_flux_to_total_pole_mass H.outside C B a b read
    H.selectedEnd.ι r r0 far f fs 1 inside marked
  exact actual_recovery_genuine_original_end_angular_flux_via_any_protected_sweep P.mpActualEuclideanCenter τ W r K ck avoid
    T S₀ sweep (P.actualMPMarkedPencil a b) Bs (fun z _=>skew z)
    (P.mp_actual_marked_signed_pencil_closed_on_the_true_complement a b) f fs 1 atEnd
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_any_registered_protected_original_cut_reads_the_model_pencil
