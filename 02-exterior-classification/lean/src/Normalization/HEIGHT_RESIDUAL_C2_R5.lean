import TOD2_NORM_LIFT_VOLTERRA_R2
import GEODESIC_PATH_NEMYTSKII_C2_R4
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual Banach-space parameter map for the same scalar height
equation. s and x are sent to constant/coordinate paths; the only
unknown is the real y path. Differentiating the actual map in y
reads its real vertical Volterra integral. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 4700000
local notation "X" => (ℝ×ℝ)
abbrev HeightPhase := ℝ×(X×ℝ)
abbrev HeightParameters := X×HeightPath
abbrev HeightPhasePath := C(Time,HeightPhase)

def heightTimePath : HeightPhasePath :=
  ⟨fun t=>(t.val,(0,0)),continuous_subtype_val.prodMk continuous_const⟩

def heightLiftAlgebraic : HeightParameters→ₗ[ℝ]HeightPhasePath where
  toFun q := ⟨fun t=>(0,(q.1,q.2 t)),continuous_const.prodMk (continuous_const.prodMk q.2.continuous)⟩
  map_add' p q := by
    apply ContinuousMap.ext
    intro t
    change (0,((p+q).1,(p+q).2 t))=((0,(p.1,p.2 t)):HeightPhase)+(0,(q.1,q.2 t))
    rw [Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,Prod.mk_add_mk,Prod.mk_add_mk,zero_add]
    rfl
  map_smul' r q := by
    apply ContinuousMap.ext
    intro t
    change (0,(r • q.1,r • q.2 t))=(r • (0:ℝ),(r • q.1,r • q.2 t))
    rw [smul_zero]

theorem heightLiftAlgebraic_apply (q : HeightParameters) (t : Time) :
    heightLiftAlgebraic q t=(0,(q.1,q.2 t)) := rfl

def heightLiftLinear : HeightParameters→L[ℝ]HeightPhasePath :=
  heightLiftAlgebraic.mkContinuous 1 (by
    intro q
    apply (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg q))).mpr
    intro t
    rw [heightLiftAlgebraic_apply]
    simp only [Prod.norm_def,norm_zero,one_mul]
    exact max_le ((norm_nonneg q.1.1).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le (le_max_left _ _) ((q.2.norm_coe_le_norm t).trans (le_max_right _ _))))

theorem heightLiftLinear_apply (q : HeightParameters) (t : Time) :
    heightLiftLinear q t=(0,(q.1,q.2 t)) := rfl

def heightLift (q : HeightParameters) : HeightPhasePath := heightTimePath+heightLiftLinear q

theorem heightLift_apply (q : HeightParameters) (t : Time) : heightLift q t=(t.val,(q.1,q.2 t)) := by
  unfold heightLift
  rw [ContinuousMap.add_apply,heightLiftLinear_apply]
  change ((t.val,(0,0)):HeightPhase)+(0,(q.1,q.2 t))=(t.val,(q.1,q.2 t))
  simp

def heightResidual (F : HeightPhase→ℝ) (hF : Continuous F) (q : HeightParameters) : HeightPath :=
  q.2-heightVolterra (1:HeightPath) (GeodesicPath.pathPostcompose F hF (heightLift q))

theorem heightResidual_contDiff_two (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) :
    ContDiff ℝ (1+1) (heightResidual F hF.continuous) := by
  have L : ContDiff ℝ (1+1) heightLift := contDiff_const.add heightLiftLinear.contDiff
  have T := (heightVolterra (1:HeightPath)).contDiff.comp ((GeodesicPath.pathPostcompose_contDiff_two F hF).comp L)
  exact contDiff_snd.sub T

def heightVerticalSlope (F : HeightPhase→ℝ) (hc : Continuous (fderiv ℝ F)) (q : HeightParameters) :
    HeightPath :=
  ⟨fun t=>fderiv ℝ F (heightLift q t) (0,(0,1)),
    (hc.comp (heightLift q).continuous).clm_apply continuous_const⟩

theorem heightResidual_true_vertical_derivative
    (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) (q : HeightParameters) :
    let c := ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous
    let A := heightVerticalSlope F c q
    (fderiv ℝ (heightResidual F hF.continuous) q).comp
      (ContinuousLinearMap.inr ℝ X HeightPath)=
      (ContinuousLinearMap.id ℝ HeightPath)-heightVolterra A := by
  intro c A
  let J := heightVolterra (1:HeightPath)
  let M := GeodesicPath.pointwiseActionL (GeodesicPath.pathPostcompose (fderiv ℝ F) c (heightLift q))
  let R := ContinuousLinearMap.snd ℝ X HeightPath-J.comp (M.comp heightLiftLinear)
  have L : HasFDerivAt heightLift heightLiftLinear q := heightLiftLinear.hasFDerivAt.const_add _
  have P : HasFDerivAt (GeodesicPath.pathPostcompose F hF.continuous) M (heightLift q) :=
    GeodesicPath.pathPostcompose_hasFDerivAt_of_continuousDerivative F hF.continuous
      (hF.differentiable (by decide)) c _
  have d : HasFDerivAt (heightResidual F hF.continuous) R q :=
    hasFDerivAt_snd.sub (J.hasFDerivAt.comp q (P.comp q L))
  rw [d.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  have B : M (heightLiftLinear (0,v))=⟨fun t=>A t*v t,A.continuous.mul v.continuous⟩ := by
    apply ContinuousMap.ext
    intro t
    have V : (M (heightLiftLinear (0,v))) t=
        fderiv ℝ F (heightLift q t) (heightLiftLinear (0,v) t) :=
      GeodesicPath.pointwiseAction_apply _ _ _
    rw [V,heightLiftLinear_apply]
    change fderiv ℝ F (heightLift q t) ((0,(0,v t)):HeightPhase)=A t*v t
    have k : ((0,(0,v t)):HeightPhase)=v t • ((0,(0,1)):HeightPhase) := by
      change (0,(0,v t))=(v t*(0:ℝ),(v t • (0:X),v t*(1:ℝ)))
      simp
    rw [k,map_smul,smul_eq_mul,mul_comm]
    rfl
  change v-J (M (heightLiftLinear (0,v)))=v-heightVolterra A v
  rw [B]
  congr 1
  apply ContinuousMap.ext
  intro t
  change heightPrimitive (1:HeightPath) ⟨fun t=>A t*v t,A.continuous.mul v.continuous⟩ t.val=
    heightPrimitive A v t.val
  unfold heightPrimitive
  apply intervalIntegral.integral_congr
  intro r _
  simp

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.heightResidual_contDiff_two
#print axioms EMClassification.RadialLiftIVP.heightResidual_true_vertical_derivative
