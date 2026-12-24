import TOD6_HORIZON_GENERATOR_ACTUAL_AUGMENTED_TRANSPORT_FIELD_R3
import TOD6_HORIZON_GENERATOR_SMOOTH_ODE_TRUE_ARC_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

theorem generator_augmented_transport_actual_projections
    (G : Cov2) (O : Set SpaceTimeModel)
    (f : ℝ → GeneratorTransportState)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (f t).1.1 ∈ O ∧
      HasDerivAt f (generatorTransportVector G (f t)) t) :
    TrueGeodesicArc G O (Prod.fst ∘ f) (Icc (0:ℝ) 1) ∧
      ParallelAlong G (Prod.fst ∘ f) (Prod.snd ∘ f) := by
  refine ⟨?_,?_⟩
  · intro t ht
    exact ⟨(h t ht).1,(h t ht).2.fst⟩
  · intro t ht
    unfold CovDerivAt
    rw [zero_sub]
    exact (h t ht).2.snd

theorem generator_augmented_transport_smooth_original_fixed_box
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g) (p : M)
    {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target) (K : SpaceTimeModel) :
    let G := coordTensor g p
    ∃ (T : ℝ) (_hT : 0 < T) (O : Set GeneratorTransportState),
      IsOpen O ∧ ((z,0),K) ∈ O ∧ ∃ sol : GeneratorTransportState → C(TimeBox T,GeneratorTransportState),
        (∀ q ∈ O, ContDiffAt ℝ ∞ sol q) ∧
        (∀ t : TimeBox T, sol ((z,0),K) t = ((z,0),K)) ∧
        ∀ q ∈ O, ∃ c : ℝ → GeneratorTransportState, c 0 = q ∧
          (∀ t : TimeBox T, c t.val = sol q t) ∧
          ∀ t ∈ Icc (-T) T, (c t).1.1 ∈ (extChartAt STModel p).target ∧
            HasDerivAt c (generatorTransportVector G (c t)) t := by
  dsimp only
  exact generator_actual_smooth_ode_on_open_equilibrium
    (generatorTransportVector (coordTensor g p))
    ((isOpen_extChartAt_target p).preimage continuous_fst.fst)
    (generator_transport_vector_smooth g hg hL p) hz
    (generator_transport_vector_rest (coordTensor g p) z K)

end
end EMClassification
#print axioms EMClassification.generator_augmented_transport_actual_projections
#print axioms EMClassification.generator_augmented_transport_smooth_original_fixed_box