import integration_tod3.SpinActualMarkedTrueDiracCurrent
import integration_tod3.SpinActualMarkedNormalizedSpinor
import integration_tod3.RestActualAtlasLapseCurrent

/-! A genuine smooth weighted spin current in the actual atlas.
Both vector slots and the regularizing factor use the same
physical section, metric and chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedNormCoordinateGradient (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (p : M) (y : SpaceModel) : SpaceModel :=
  restMassActualAtlasLapseCurrent A (fun x=>F.squaredNorm (ψ x)+1) p y-
    restMassActualAtlasLapseCurrent A (fun x=>F.squaredNorm (ψ x)) p y

theorem markedNormCoordinateGradient_smooth (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) (p : M) :
    ContDiffOn ℝ ∞ (F.markedNormCoordinateGradient ψ p) (A.chart p).target := by
  have U : restActualSpatialWrittenSmooth A (fun x=>F.squaredNorm (ψ x)) :=
    F.actual_marked_norm_smooth_square ψ Ψ
  exact (rest_mass_actual_atlas_lapse_current_smooth A _ (fun a=>(U a).add contDiffOn_const) p).sub
    (rest_mass_actual_atlas_lapse_current_smooth A (fun x=>F.squaredNorm (ψ x)) U p)

theorem markedNormCoordinateGradient_recharts (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    fderiv ℝ (A.transition p q) (A.chart p x) (F.markedNormCoordinateGradient ψ p (A.chart p x))=
      F.markedNormCoordinateGradient ψ q (A.chart q x) := by
  have U : restActualSpatialWrittenSmooth A (fun x=>F.squaredNorm (ψ x)) :=
    F.actual_marked_norm_smooth_square ψ Ψ
  unfold markedNormCoordinateGradient
  rw [map_sub,
    rest_mass_actual_atlas_lapse_current_same_physical_vector A _ (fun a=>(U a).add contDiffOn_const) p q x
      ⟨hp,hq⟩,
    rest_mass_actual_atlas_lapse_current_same_physical_vector A (fun x=>F.squaredNorm (ψ x)) U p q x ⟨hp,hq⟩]

theorem markedNormCoordinateGradient_true_inverse_metric_read
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (p : M) {y : SpaceModel} (hy : y∈(A.chart p).target) :
    F.markedNormCoordinateGradient ψ p y=WithLp.toLp 2
      ((A.metric p y)⁻¹.mulVec (normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ψ p z)) y)) := by
  let e := A.chart p
  let U := fun z=>F.squaredNorm (ψ (e.symm z))
  let u := fun z=>sqSpin (F.writtenSection ψ p z)
  have S : DifferentiableAt ℝ U y := by
    have C := ((F.actual_marked_norm_smooth_square ψ Ψ) p y hy).contDiffAt (e.open_target.mem_nhds hy)
    exact C.differentiableAt (by simp)
  have E : U=ᶠ[𝓝 y]u := (e.open_target.eventually_mem hy).mono
    (fun z hz=>F.squaredNorm_writtenSection ψ p z hz)
  have g1 : normCutSpatialPartial (fun z=>U z+1) y=normCutSpatialPartial U y := by
    funext i
    have V : HasFDerivAt (fun z=>U z+1) (fderiv ℝ U y) y := S.hasFDerivAt.add_const 1
    rw [normCutSpatialPartial,normCutSpatialPartial,V.fderiv]
  have g2 : normCutSpatialPartial U y=normCutSpatialPartial u y := by
    funext i
    unfold normCutSpatialPartial
    rw [E.fderiv_eq]
  apply PiLp.ext
  intro i
  change (U y+1)*(restMassNativeGradient (A.metric p) (fun z=>U z+1) y i)-
    U y*(restMassNativeGradient (A.metric p) U y i)=
      ((A.metric p y)⁻¹.mulVec (normCutSpatialPartial u y)) i
  unfold restMassNativeGradient
  rw [g1,g2,Matrix.mulVec,dotProduct]
  ring

def markedSpinEnergyVector (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (p : M) (y : SpaceModel) : SpaceModel :=
  let a := ((F.markedPhysicalSpinRegularizer τ ψ ((A.chart p).symm y))⁻¹)^2
  a • (F.markedNormCoordinateGradient ψ p y+(2:ℝ) • WithLp.toLp 2 (F.markedDiracBilinearCurrent ψ p y))

theorem markedSpinEnergyVector_smooth
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ) (p : M) :
    ContDiffOn ℝ ∞ (F.markedSpinEnergyVector τ ψ p) (A.chart p).target := by
  let B := fun y=>WithLp.toLp 2 (F.markedDiracBilinearCurrent ψ p y)
  have Bs : ContDiffOn ℝ ∞ B (A.chart p).target := by
    rw [show B=(fun y=>∑ i : Ix3,B y i • endUnitAxis i) from
      funext (fun y=>(sum_smul_endUnitAxis (B y)).symm)]
    exact ContDiffOn.sum (fun i _=>
      (F.actual_markedDiracBilinearCurrent_written_smooth ψ Ψ p i).smul contDiffOn_const)
  have As := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).2
  exact ((As p).pow 2).smul ((F.markedNormCoordinateGradient_smooth ψ Ψ p).add (Bs.const_smul 2))

theorem actual_markedSpinEnergyVector_pushes_true_chart_derivative
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    fderiv ℝ (A.transition p q) (A.chart p x) (F.markedSpinEnergyVector τ ψ p (A.chart p x))=
      F.markedSpinEnergyVector τ ψ q (A.chart q x) := by
  let J := fderiv ℝ (A.transition p q) (A.chart p x)
  let u := WithLp.toLp 2 (F.markedDiracBilinearCurrent ψ p (A.chart p x))
  let v := WithLp.toLp 2 (F.markedDiracBilinearCurrent ψ q (A.chart q x))
  have B : J u=v := by
    have E := F.actual_markedDiracBilinearCurrent_pushes_true_Jacobian ψ smooth (F.smooth_is_C1 Ψ) hp hq
    apply PiLp.ext
    intro i
    exact (congrFun (actual_spatial_transfer_vector J u) i).symm.trans (congrFun E i)
  unfold markedSpinEnergyVector
  dsimp only
  rw [map_smul,map_add,map_smul,F.markedNormCoordinateGradient_recharts ψ Ψ hp hq]
  change _ • (_+(2:ℝ) • J u)=_ • (_+(2:ℝ) • v)
  rw [B,(A.chart p).left_inv hp,(A.chart q).left_inv hq]

#print axioms markedNormCoordinateGradient_true_inverse_metric_read
#print axioms markedSpinEnergyVector_smooth
#print axioms actual_markedSpinEnergyVector_pushes_true_chart_derivative
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
