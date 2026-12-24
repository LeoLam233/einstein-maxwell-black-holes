import C30RTod5TheActualChargedCylindricalNormalModelPaysItsWholePositiveScreenAndExactTemporalDualInTheSameTravelFrame
import C30RSeatEndsTheCommonMetricReadByEveryPhysicalNormalizedExtremeAnnulusIsPreciselyTheExplicitStaticTimeAndCorotatingAngularModelOfItsOwnOriginalScreenAtEveryGenuineLaunchPoint

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

def c30rTod5OriginalExtremeCoframeLeg (σ:ℝ)(W:Ω)(v:E):E:=
  c30rTod5CanonicalTravelSlots.symm (σ*v 0,v 1,(v 2,v 3)-(σ*v 0) • W)

def c30rTod5NativeRepackedExtremeModelBilinear (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Γ:ℝ)(W:Ω):E→L[ℝ]E→L[ℝ]ℝ:=
  let D:=(c30rTod5CanonicalTravelSlots:E→L[ℝ]ℝ×ℝ×Ω)
  let t: E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)).comp D
  let r: E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω)).comp D)
  let a: E→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω)).comp D)
  let b:=a+t.smulRight W
  (-Γ) • t.smulRight t+Γ • r.smulRight r+γ.bilinearComp b b

theorem c30rTod5_the_genuine_repacked_charged_model_bilinear_reads_its_true_static_time_expression
    (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Γ:ℝ)(W:Ω)(u v:E):
    c30rTod5NativeRepackedExtremeModelBilinear γ Γ W u v=
      actualNHDegenerateStaticTimeModel γ Γ 1 W (c30rTod5CanonicalTravelSlots u) (c30rTod5CanonicalTravelSlots v):=by
  change (-Γ)*(u 0*(v 0))+Γ*(u 1*(v 1))+γ ((u 2,u 3)+(u 0) • W) ((v 2,v 3)+(v 0) • W)=_
  simp only [actualNHDegenerateStaticTimeModel,one_pow,one_mul,div_one]
  change _=Γ*((-1:ℝ)*(u 0)*(v 0)+u 1*v 1)+γ ((u 2,u 3)+(u 0) • W) ((v 2,v 3)+(v 0) • W)
  ring

theorem c30rTod5_the_same_physical_extreme_model_in_native_columns_is_its_exact_compensated_cylindrical_gram
    (G:Cov2)(z:E)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Γ σ:ℝ)(sg:σ^2=1)(W:Ω)
    (same:∀i j:Ix4,G z i j=actualNHDegenerateStaticTimeModel γ Γ 1 W
      (c30rTod5CanonicalTravelSlots (eAxis i)) (c30rTod5CanonicalTravelSlots (eAxis j))):
    (fun i j:Ix4=>chartB G z (c30rTod5OriginalExtremeCoframeLeg σ W (eAxis i))
      (c30rTod5OriginalExtremeCoframeLeg σ W (eAxis j)))=
      c30rTod5NormalizedOriginalExtremeCapFourMatrix Γ γ :=by
  let B:=c30rTod5NativeRepackedExtremeModelBilinear γ Γ W
  have pair:∀u v:E,chartB G z u v=B u v:=by
    intro u v
    have h(i j:Ix4):chartB G z (eAxis i) (eAxis j)=B (eAxis i) (eAxis j):=by
      rw [chartB_axes,same]
      exact (c30rTod5_the_genuine_repacked_charged_model_bilinear_reads_its_true_static_time_expression γ Γ W (eAxis i) (eAxis j)).symm
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,h]
  let D:=c30rTod5CanonicalTravelSlots
  let V:=c30rTod5OriginalExtremeCoframeLeg σ W
  have val(u v:E):chartB G z (V u) (V v)=Γ*(-u 0*v 0+u 1*v 1)+γ (u 2,u 3) (v 2,v 3):=by
    rw [pair]
    change c30rTod5NativeRepackedExtremeModelBilinear γ Γ W (V u) (V v)=_
    rw [c30rTod5_the_genuine_repacked_charged_model_bilinear_reads_its_true_static_time_expression]
    change actualNHDegenerateStaticTimeModel γ Γ 1 W
      (D (D.symm (σ*u 0,u 1,(u 2,u 3)-(σ*u 0) • W))) (D (D.symm (σ*v 0,v 1,(v 2,v 3)-(σ*v 0) • W)))=_
    rw [D.apply_symm_apply,D.apply_symm_apply]
    exact c30rTod5_the_actual_normalized_extreme_writers_own_corotating_model_pays_its_exact_compensated_time_and_spatial_pair Γ σ sg γ W (D u) (D v)
  ext i j
  change chartB G z (V (eAxis i)) (V (eAxis j))=_
  rw [val]
  fin_cases i <;> fin_cases j <;>
    simp [c30rTod5NormalizedOriginalExtremeCapFourMatrix,eAxis,show (((0:ℝ),0):Ω)=0 by rfl] <;> ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_repacked_charged_model_bilinear_reads_its_true_static_time_expression
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_extreme_model_in_native_columns_is_its_exact_compensated_cylindrical_gram
