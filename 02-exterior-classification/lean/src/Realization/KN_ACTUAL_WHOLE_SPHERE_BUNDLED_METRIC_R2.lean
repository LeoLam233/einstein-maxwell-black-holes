import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_METRIC_AND_POTENTIAL_R4
import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPLETE_SQUARE_R3

/-! The explicit all-sphere KN tensor is bundled as a real bilinear
form in the native velocity slots, before pulling back by the true
five differentials. It is the same metric both in BL and across a
specified signed horizon collar. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false

local notation "E" => KNModelVelocity

def knActualVelocityTime : E→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin 3→ℝ))

def knActualVelocityRadius : E→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin 3→ℝ))

def knActualVelocitySphere (i:Fin 3) : E→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (Fin 3→ℝ))

def knActualVelocityAzimuth (n:Fin 3→ℝ) : E→L[ℝ]ℝ :=
  n 0 • knActualVelocitySphere 1-n 1 • knActualVelocitySphere 0

def knActualVelocityEta (a:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]ℝ :=
  knActualVelocityTime-a • knActualVelocityAzimuth n

def knActualWholeSphereAngularBilinear (A a:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  let σ:=wholeSphereSigma A a n
  let az:=knActualVelocityAzimuth n
  let t:=knActualVelocityTime
  σ • ((knActualVelocitySphere 0).smulRight (knActualVelocitySphere 0)+
       (knActualVelocitySphere 1).smulRight (knActualVelocitySphere 1)+
       (knActualVelocitySphere 2).smulRight (knActualVelocitySphere 2))+
  (a^2*(A+σ)/σ) • az.smulRight az-
  (a*A/σ) • (t.smulRight az+az.smulRight t)+
  (a^2*(1-(n 2)^2)/σ) • t.smulRight t

def knActualWholeSphereExteriorBilinear (A a Δ:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  let σ:=wholeSphereSigma A a n
  let η:=knActualVelocityEta a n
  let r:=knActualVelocityRadius
  ((-Δ)/σ) • η.smulRight η+(σ/Δ) • r.smulRight r+knActualWholeSphereAngularBilinear A a n

def knActualWholeSphereSignedBilinear (A a Δ ε:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  let σ:=wholeSphereSigma A a n
  let η:=knActualVelocityEta a n
  let r:=knActualVelocityRadius
  ((-Δ)/σ) • η.smulRight η+ε • (η.smulRight r+r.smulRight η)+knActualWholeSphereAngularBilinear A a n

theorem kn_actual_bundled_whole_sphere_metrics_read_exactly (A a Δ ε:ℝ) (n:Fin 3→ℝ) (v w:E) :
    knActualWholeSphereExteriorBilinear A a Δ n v w=wholeSphereKNExteriorMetric A a Δ n v w∧
    knActualWholeSphereSignedBilinear A a Δ ε n v w=wholeSphereKNSignedCollarMetric A a Δ ε n v w := by
  constructor <;>
    simp [knActualWholeSphereExteriorBilinear,knActualWholeSphereSignedBilinear,knActualWholeSphereAngularBilinear,
      knActualVelocityEta,knActualVelocityTime,knActualVelocityRadius,knActualVelocitySphere,
      knActualVelocityAzimuth,wholeSphereKNExteriorMetric,wholeSphereKNSignedCollarMetric,wholeSphereKNeta,
      wholeSphereKNAngularPart,smoothAzimuthSphereForm,smul_eq_mul] <;> ring

theorem kn_actual_whole_sphere_BL_metric_is_same_causal_square
    (P:Parameters) (r:ℝ) (n:Fin 3→ℝ) (v:E)
    (N:actualSphereSquare n=1) :
    knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n v v=
      actualKNAmbientSphereSquare P r v.1.1 v.1.2 n v.2 := by
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly (radialA P r) P.spin
    (radialDelta P r) 1 n v v).1]
  have axisSq : 1-n 2^2=actualAxisSquare n := by
    unfold actualSphereSquare at N
    unfold actualAxisSquare
    linarith only [N]
  unfold wholeSphereKNExteriorMetric wholeSphereKNAngularPart wholeSphereKNeta
    actualKNAmbientSphereSquare
  dsimp only
  unfold wholeSphereSigma
  rw [axisSq]
  unfold sigma actualAzimuthSurplus actualSphereSquare
  simp only [div_eq_mul_inv]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_bundled_whole_sphere_metrics_read_exactly
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_BL_metric_is_same_causal_square
