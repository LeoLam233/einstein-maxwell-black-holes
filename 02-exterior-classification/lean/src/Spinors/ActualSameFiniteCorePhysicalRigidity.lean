import integration_tod3.SpinActualGrowingCorePairedRigidity
import integration_tod3.SpinActualNormalizedPhysicalCore
import integration_tod3.RestActualMassPositiveAtlas

/-! Close the geometric defects on the same true original compact
core from its own fixed-annulus mass and the same strong parallel
spin limit. The original Maxwell/graph fields are only read on
this physical half. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry SpinEnd SpinRigidity RestHarmonic EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11400000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [PreconnectedSpace M]
  {A : ActualSpatialMetricAtlas M} [IsFiniteMeasure A.volume]

theorem actual_original_finite_core_same_parallel_limit_erases_geometric_defects
    (F : ActualC30RMarkedSpinLift A) (S : M→ActualPairSlot)
    (Pc : Continuous (fun x=>defectQuadratic (S x)))
    (τ : ℕ→M→ℝ) (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ξ : ∀ x,F.PhysicalFiber x)
    (ξc : Continuous (F.markedPhysicalSpinNorm ξ))
    (par : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>F.squaredNorm (ξ y)) x))
    (γ : ℝ) (γ₀ : 0<γ)
    (large : ∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 A.volume (τ n) (ψ n)) :
    let q := F.markedPhysicalSpinNorm ξ
    let u := fun n=>F.markedPhysicalSpinNorm (F.actualGrowingCoreUnitSpinor A.volume (τ n) (ψ n))
    (∀ n,AEStronglyMeasurable (u n) A.volume) →
    (∀ n,Integrable (fun x=>(u n x)^2) A.volume) →
    (∀ n,Integrable (fun x=>(u n x-q x)^2) A.volume) →
    Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂A.volume) atTop (𝓝 0) →
    (∀ n,Integrable (fun x=>defectQuadratic (S x)*(u n x)^2) A.volume) →
    Tendsto (fun n=>∫ x,defectQuadratic (S x)*(u n x)^2 ∂A.volume) atTop (𝓝 0) →
    (∀ x,0<q x) ∧
    ∀ x,(S x).K₂=0 ∧ (S x).E₁=0 ∧ (S x).B₁=0 ∧ (S x).c=0 ∧ (S x).magnetic=0 := by
  intro q u um ui Ie es Di ds
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  let x := fun n=>F.actualGrowingCoreUnscaledL2 A.volume (τ n) (ψ n)
  have q₀ (x : M) : 0≤q x := Real.sqrt_nonneg _
  have q2 : (fun x=>(q x)^2)=(fun x=>F.squaredNorm (ξ x)) :=
    funext fun x=>Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative _)
  have P : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>(q y)^2) x) := by rw [q2]; exact par
  have Q (n : ℕ) : MemLp (u n) 2 A.volume := by
    apply (memLp_two_iff_integrable_sq_norm (um n)).mpr
    simpa only [Real.norm_eq_abs,sq_abs] using ui n
  have J : MemLp (u 0-q) 2 A.volume := by
    apply (memLp_two_iff_integrable_sq_norm ((um 0).sub ξc.aestronglyMeasurable)).mpr
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using Ie 0
  have qL : MemLp q 2 A.volume := by
    convert (Q 0).sub J using 1
    abel
  have read (n : ℕ) : actualScalarL2Size A.volume (u n)=x n/(1+x n) :=
    (F.actual_growing_same_physical_normalized_mass_on_whole_core A.volume (τ n) (ψ n)).1
  exact actual_growing_core_nonvanishing_erases_same_paired_geometry S Pc u q Q qL q₀ ξc P es x read γ γ₀ large Di ds

#print axioms actual_original_finite_core_same_parallel_limit_erases_geometric_defects
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
