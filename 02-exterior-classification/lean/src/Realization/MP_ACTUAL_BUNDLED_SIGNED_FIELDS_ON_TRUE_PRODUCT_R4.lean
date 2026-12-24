import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_FARADAY_PULL_R5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The two scalar rotating-frame formulas are actual bilinear
fields on the original open signed spherical product, using
only its five real observable differentials. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel
local notation "V" => KNModelVelocity
variable {k:ℕ}

def mpActualVelocityRadialAngular : V→L[ℝ](ℝ×Spatial) :=
  knActualVelocityRadius.prod (ContinuousLinearMap.snd ℝ (ℝ×ℝ) Spatial)

def mpActualVelocityOnlyAngular : V→L[ℝ](ℝ×Spatial) :=
  (0:V→L[ℝ]ℝ).prod (ContinuousLinearMap.snd ℝ (ℝ×ℝ) Spatial)

def mpActualNativeSignedBundledMetric (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial) :
    V→L[ℝ]V→L[ℝ]ℝ :=
  P.mpSignedCollarMetricTime i x • knActualVelocityTime.smulRight knActualVelocityTime+
  P.mpSignedCollarMetricCross i ε x • (knActualVelocityTime.smulRight knActualVelocityRadius+
    knActualVelocityRadius.smulRight knActualVelocityTime)+
  P.mpSignedCollarMetricRadial i x • knActualVelocityRadius.smulRight knActualVelocityRadius+
  P.mpSignedCollarMetricAngular i x • (∑j:Ix3,(knActualVelocitySphere j).smulRight (knActualVelocitySphere j))

def mpActualNativeSignedBundledFaraday (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial) :
    V→L[ℝ]V→L[ℝ]ℝ :=
  let d:=(fderiv ℝ (P.mpSignedActualPotentialScalar i) x).comp mpActualVelocityRadialAngular
  let h:=(fderiv ℝ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) x).comp mpActualVelocityOnlyAngular
  let a:= -x.1*(P.mpSignedCollarLeading i x)^2/(P.mpSignedCollarDenominator i x)^2
  knNativeWedge d knActualVelocityTime - ε • knNativeWedge (a • h) knActualVelocityRadius

theorem mp_actual_real_bundled_signed_fields_are_original_formulas
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial) (u v:V) :
    P.mpActualNativeSignedBundledMetric i ε x u v=P.mpActualSignedNativeMetric i ε x u v ∧
    P.mpActualNativeSignedBundledFaraday i ε x u v=P.mpActualSignedNativeFaraday i ε x u v := by
  constructor
  · simp [mpActualNativeSignedBundledMetric,mpActualSignedNativeMetric,mpSignedActualRadialTime,
      spatialDot,smul_eq_mul,knActualVelocityTime,knActualVelocityRadius,knActualVelocitySphere,
      Fin.sum_univ_three]
    ring
  · simp [mpActualNativeSignedBundledFaraday,mpActualSignedNativeFaraday,
      kn_same_native_wedge_true_evaluation,mpActualSignedWeightedAngular,mpActualRegularAngularJet,
      mpActualVelocityRadialAngular,mpActualVelocityOnlyAngular,smul_eq_mul,knActualVelocityTime,
      knActualVelocityRadius]
    ring_nf
    simp

variable (U:Opens ℝ) [ChartedSpace E (KNTrueOpenProduct U)]

def mpActualSignedProductMetric (P:MPCenters k) (i:Fin k) (ε:ℝ) :
    MetricField (KNTrueOpenProduct U) := fun p=>by
  change E→L[ℝ]E→L[ℝ]ℝ
  let J:=knActualNativeOpenVelocity U p
  let B:=P.mpActualNativeSignedBundledMetric i ε (p.2.1.val,p.2.2.val)
  exact ((ContinuousLinearMap.compL ℝ E V ℝ).flip J).comp (B.comp J)

def mpActualSignedProductFaraday (P:MPCenters k) (i:Fin k) (ε:ℝ) :
    MetricField (KNTrueOpenProduct U) := fun p=>by
  change E→L[ℝ]E→L[ℝ]ℝ
  let J:=knActualNativeOpenVelocity U p
  let B:=P.mpActualNativeSignedBundledFaraday i ε (p.2.1.val,p.2.2.val)
  exact ((ContinuousLinearMap.compL ℝ E V ℝ).flip J).comp (B.comp J)

theorem mp_actual_signed_product_two_fields_are_same_true_tangent_words
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:KNTrueOpenProduct U) (u v:TVec x) :
    mpActualSignedProductMetric U P i ε x u v=
      P.mpActualSignedNativeMetric i ε (x.2.1.val,x.2.2.val) (knActualNativeOpenVelocity U x u) (knActualNativeOpenVelocity U x v) ∧
    mpActualSignedProductFaraday U P i ε x u v=
      P.mpActualSignedNativeFaraday i ε (x.2.1.val,x.2.2.val) (knActualNativeOpenVelocity U x u) (knActualNativeOpenVelocity U x v) :=
  P.mp_actual_real_bundled_signed_fields_are_original_formulas i ε (x.2.1.val,x.2.2.val) _ _

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_real_bundled_signed_fields_are_original_formulas
#print axioms EMClassification.MPCenters.mp_actual_signed_product_two_fields_are_same_true_tangent_words
