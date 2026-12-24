import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_ORIGINAL_UNIQUE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_UNIT_ENDPOINT_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def GeneratorTransportFlight (u w : (M × SpaceTimeModel) × SpaceTimeModel) : Prop :=
  ∃ c : ℝ → (M × SpaceTimeModel) × SpaceTimeModel, c 0 = u ∧ c 1 = w ∧
    ∀ t ∈ Icc (0:ℝ) 1, H.GeneratorTransportAt c t

theorem generatorTransportFlight_unique {u v w : (M × SpaceTimeModel) × SpaceTimeModel}
    (hv : H.GeneratorTransportFlight u v) (hw : H.GeneratorTransportFlight u w) :
    v = w := by
  obtain ⟨c,hc0,hc1,hc⟩ := hv
  obtain ⟨d,hd0,hd1,hd⟩ := hw
  have he := generator_transport_unique hc hd (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))
    (hc0.trans hd0.symm)
  exact hc1.symm.trans ((he (right_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))).trans hd1)

def generatorActualTransportEnd (z : (M × SpaceTimeModel) × SpaceTimeModel) :
    (M × SpaceTimeModel) × SpaceTimeModel := by
  classical
  exact if h : ∃ w, H.GeneratorTransportFlight z w then Classical.choose h else z

theorem generatorActualTransportEnd_eq {z w : (M × SpaceTimeModel) × SpaceTimeModel}
    (h : H.GeneratorTransportFlight z w) :
    H.generatorActualTransportEnd z = w := by
  classical
  have he : ∃ w, H.GeneratorTransportFlight z w := ⟨w,h⟩
  rw [generatorActualTransportEnd,dite_eq_left he]
  exact H.generatorTransportFlight_unique (Classical.choose_spec he) h

/-- The canonical transported vector and genuine geodesic velocity
have one common smooth writing in any admissible short chart. -/
theorem generator_actual_transport_written_smooth (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target) (K : SpaceTimeModel) :
    ∃ U : Set GeneratorTransportState, IsOpen U ∧ ((z,0),K) ∈ U ∧
      ∃ Ep : GeneratorTransportState → GeneratorTransportState,
        (∀ q ∈ U, ContDiffAt ℝ ∞ Ep q) ∧
        ∀ q ∈ U, H.generatorActualTransportEnd (generatorTransportOut p q) =
          generatorTransportOut p (Ep q) := by
  obtain ⟨U,hU,hzU,Ep,hEp,_,hSolve⟩ :=
    generator_augmented_actual_unit_endpoint_smooth H.g H.g_smooth H.lorentz p hz K
  refine ⟨U,hU,hzU,Ep,hEp,?_⟩
  intro q hq
  obtain ⟨c,hc0,hc1,hc⟩ := hSolve q hq
  apply H.generatorActualTransportEnd_eq
  refine ⟨generatorTransportOut p ∘ c,congrArg _ hc0,congrArg _ hc1,?_⟩
  intro t ht
  exact H.generator_transportAt_of_true_written p (hc t ht).1 (hc t ht).2


theorem generatorActualTransportEnd_preserves_actual_geodesic_phase
    {z : (M × SpaceTimeModel) × SpaceTimeModel}
    (hz : ∃ w, H.GeneratorTransportFlight z w) :
    (H.generatorActualTransportEnd z).1 = H.actualExpPhase z.1 := by
  obtain ⟨w,hw⟩ := hz
  rw [H.generatorActualTransportEnd_eq hw]
  obtain ⟨c,hc0,hc1,hc⟩ := hw
  symm
  exact H.actualExpPhase_eq_of_true_flight ⟨by norm_num,Prod.fst ∘ c,
    congrArg Prod.fst hc0,congrArg Prod.fst hc1,fun t ht => (hc t ht).geo⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.generator_actual_transport_written_smooth

#print axioms EMClassification.ClassificationInput.generatorActualTransportEnd_preserves_actual_geodesic_phase