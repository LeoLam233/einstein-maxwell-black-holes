import TOD2_NORM_TRANSVERSE_COLLAR_C2
import TOD2_NORM_ACTUAL_SATURATED_HEIGHT_PHASE_R2

/-! The convex collar was parametrized by τ=w/R(x) to
choose one global primitive. This change back to the
actual physical w makes the original transverse axes
literal, so the w derivative is not charged an R factor. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 2850000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder

def normPhysicalUnscaledTransverseCollar (Z : ℝ) (v : X→ℝ) (a : U) : E :=
  RadialLiftIVP.normOriginalPlanarPhysicalPoint a.2 (Z+v a.2+a.1)

def normNormalizedFromPhysicalTransverse (Z : ℝ) (a : U) : U :=
  (a.1/normTransverseRadius Z a.2,a.2)

theorem norm_actual_physical_unscaled_same_collar
    (Z : ℝ) (hZ : 0<Z) (v : X→ℝ) (a : U) :
    normPhysicalTransverseCollarPoint Z v (normNormalizedFromPhysicalTransverse Z a)=
      normPhysicalUnscaledTransverseCollar Z v a := by
  unfold normPhysicalTransverseCollarPoint normNormalizedFromPhysicalTransverse
    normPhysicalUnscaledTransverseCollar RadialLiftIVP.normOriginalPlanarPhysicalPoint
  rw [div_mul_cancel₀ _ (norm_transverse_radius_positive Z hZ a.2).ne']

theorem norm_actual_physical_collar_map_is_C2
    (Z : ℝ) (v : X→ℝ) (a : U) (r : ContDiffAt ℝ 2 v a.2) :
    ContDiffAt ℝ 2 (normPhysicalUnscaledTransverseCollar Z v) a := by
  unfold normPhysicalUnscaledTransverseCollar RadialLiftIVP.normOriginalPlanarPhysicalPoint
  have X₁ : ContDiffAt ℝ 2 (fun p:U=>p.2.1) a := contDiffAt_fst.comp a contDiffAt_snd
  have X₂ : ContDiffAt ℝ 2 (fun p:U=>p.2.2) a := contDiffAt_snd.comp a contDiffAt_snd
  have H : ContDiffAt ℝ 2 (fun p:U=>Z+v p.2+p.1) a :=
    (contDiffAt_const.add (r.comp a contDiffAt_snd)).add contDiffAt_fst
  exact ((X₁.smul contDiffAt_const).add (X₂.smul contDiffAt_const)).add
     (H.smul contDiffAt_const)

theorem norm_actual_physical_w_and_horizontal_axes
    (Z : ℝ) (v : X→ℝ) (a : U) (d : DifferentiableAt ℝ v a.2) (u : X) (s : ℝ) :
    fderiv ℝ (normPhysicalUnscaledTransverseCollar Z v) a (s,u)=
      RadialLiftIVP.normOriginalPlanarPhysicalPoint u (fderiv ℝ v a.2 u+s) := by
  let ap := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt (x:=a)
  let L₀ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X)
  let L₁ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X)
  have d₀ : HasFDerivAt (fun p:U=>p.2.1) L₀ a := L₀.hasFDerivAt
  have d₁ : HasFDerivAt (fun p:U=>p.2.2) L₁ a := L₁.hasFDerivAt
  have dv := d.hasFDerivAt.comp a ap
  have dz := (dv.const_add Z).add (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt
  have all := ((d₀.smul_const (endUnitAxis (0:Ix3))).add
    (d₁.smul_const (endUnitAxis (1:Ix3)))).add (dz.smul_const (endUnitAxis (2:Ix3)))
  have D := congrArg (fun T:U→L[ℝ]E=>T (s,u)) all.fderiv
  have pFun : normPhysicalUnscaledTransverseCollar Z v=
      ((fun y:U=>y.2.1 • endUnitAxis 0)+(fun y:U=>y.2.2 • endUnitAxis 1))+
        (fun y:U=>(Z+v y.2+y.1) • endUnitAxis 2) := by
    funext a'
    exact rfl
  rw [pFun]
  simpa [RadialLiftIVP.normOriginalPlanarPhysicalPoint,L₀,L₁] using D

end
end EMClassification
#print axioms EMClassification.norm_actual_physical_unscaled_same_collar
#print axioms EMClassification.norm_actual_physical_collar_map_is_C2
#print axioms EMClassification.norm_actual_physical_w_and_horizontal_axes
