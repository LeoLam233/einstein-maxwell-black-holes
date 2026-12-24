import integration_tod3.SpinActualTruncatedCoreSimplyConnected
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import DOC_ACTUAL_SIMPLY_CONNECTED_R2

/-! The actual maximal section has the topology of the actual stationary
orbit space, not an auxiliary abstract substitute. The published DOC
simple-connectivity theorem therefore reaches its same physical finite
collar truncations, even before any classification of the ends. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford SpinObstruction
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {M S I : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_B_simply_connected
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    SimplyConnectedSpace (OrbitSpace H.flow H.outside) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : SimplyConnectedSpace H.actualOutsideOpen := H.actualOutside_simplyConnected
  let i := fun q=>(D.product (0,q))
  let r := fun x=>(D.product.symm x).2
  have ic : Continuous i := D.productSmooth.continuous.comp (continuous_const.prodMk continuous_id)
  have rc : Continuous r := continuous_snd.comp D.productInverseSmooth.continuous
  have l : LeftInverse r i := by
    intro x
    change (D.product.symm (D.product (0,x))).2=x
    rw [D.product.symm_apply_apply]
  exact actual_simply_connected_retract i r ic rc l

theorem rest_mass_actual_same_original_finite_truncation_is_simply_connected
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : I→ActualTopologicalProductCollar (OrbitSpace H.flow H.outside) ActualEndUnitSphere)
    (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set (OrbitSpace H.flow H.outside)) ((C j).U : Set (OrbitSpace H.flow H.outside))))
    (J : Finset I) : SimplyConnectedSpace (actualCollarTruncationCore C b J) := by
  let _ : SimplyConnectedSpace (OrbitSpace H.flow H.outside) := rest_mass_actual_original_B_simply_connected H τ D
  exact actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J

#print axioms rest_mass_actual_original_B_simply_connected
#print axioms rest_mass_actual_same_original_finite_truncation_is_simply_connected
end
end EMClassification.Tod3.RestHarmonic
