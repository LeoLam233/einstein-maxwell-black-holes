import TOD4_GRAPH_ACTUAL_TILTED_RESTRICTED_LAPSE_JACOBI_R3
import TOD4_GRAPH_ACTUAL_TILTED_JACOBI_HARNACK_OWN_GEOMETRY

/-! A zero signed Killing lapse on the true smooth tilted
maximal patch forces tangency on a physical neighborhood.
This is the zero-lapse limit case, never a strictly stationary
graph and never division by the lapse being tested. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1700000 in
theorem actualGraph_same_tilted_maximal_patch_owns_zero_lapse_germ
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (R : ℝ) (R₀ : 0<R)
    (J : MapsTo j (ball (0:SpaceModel) R) U)
    (dim : Module.finrank ℝ SpaceTimeModel=4)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun y=>G y i k) U)
    (sym : ∀ y i k,G y i k=G y k i) (det : ∀ y∈U,(G y).det≠0)
    (ng : ∀ y∈U,∀ v,(∀ w,chartB G y w v=0)→v=0)
    (jc : ContDiffOn ℝ ∞ j (ball (0:SpaceModel) R))
    (nc : ContDiffOn ℝ ∞ n (ball (0:SpaceModel) R)) (tc : ContDiffOn ℝ ∞ T U)
    (TK : ∀ x∈ball (0:SpaceModel) R,normKillingNear G T (j x))
    (ortho : ∀ y∈ball (0:SpaceModel) R,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)
    (unit : ∀ y∈ball (0:SpaceModel) R,chartB G (j y) (n y) (n y)= -1)
    (pos : ∀ x∈ball (0:SpaceModel) R,∀ a : Tangent,a≠0→0<
      spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a)
    (maximal : ∀ y∈ball (0:SpaceModel) R,actualGraphImmersionMaximalGauge G j n y=0)
    (q₀ : -graphWrittenPair G j n (T∘j) 0=0)
    (qP : ∀ x∈ball (0:SpaceModel) R,0≤ -graphWrittenPair G j n (T∘j) x) :
    ∃ r>0,EqOn (fun x=>-chartB G (j x) (n x) (T (j x))) 0 (ball (0:SpaceModel) r) := by
  let O := ball (0:SpaceModel) R
  have met (x : SpaceTimeModel) (X : x∈U) : MetricConnectionAt G x :=
    actual_genericChartMetricConnectionAt G U Uo g sym det x X
  have sy (x : SpaceTimeModel) (X : x∈U) (a b : SpaceTimeModel) :
      chartB G x a b=chartB G x b a := (met x X).symm _ _
  have hp (x : SpaceModel) (X : x∈O) : 0<(actualGraphImmersionNativeH G j x).det :=
    (actualGraph_same_tilted_spacelike_Gram_normalizes G j x (sy _ (J X)) (pos x X)).2.1
  have jac (x : SpaceModel) (X : x∈O) :=
    actualGraph_true_same_tilted_patch_restricted_Killing_lapse_Jacobi
      G j n T U O Uo isOpen_ball x X J dim g sym det ng jc nc tc (TK x X)
      ortho unit hp (pos x X) maximal
  exact actualGraph_same_tilted_signed_lapse_vanishes_by_actual_written_Jacobi
    G j n T U Uo R R₀ J g sy det jc nc tc pos q₀ qP jac

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_maximal_patch_owns_zero_lapse_germ