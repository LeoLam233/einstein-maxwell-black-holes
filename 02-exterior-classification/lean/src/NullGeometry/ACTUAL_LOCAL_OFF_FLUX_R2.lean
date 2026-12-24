import TOD6_ACTUAL_CUTOFF_FLUX_DEF
import TOD6_ACTUAL_PARTITION_OFF_GRAPH_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A compact cutoff wholly on one side of the true frontier gives
zero on both descriptions. In the ray description the original
admitted open cell is empty, not merely given a surrogate zero cost. -/
theorem actualCutoffFluxLabels_off_graph {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ℕ → ActualEndUnitSphere) (C : ℕ → Set ActualEndUnitSphere)
    (p : M) {W : Set M} (hSrc : W ⊆ (extChartAt STModel p).source)
    (hNo : Disjoint W (frontier (H.spherePast hR t)))
    (hSide : W ⊆ H.spherePast hR t ∨ Disjoint W (H.spherePast hR t))
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (hSupp : tsupport w ⊆ W) :
    H.ActualCutoffFluxLabels hR x₀ t a C W w φ := by
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
  let cost := fun n => H.actualBeamBox_cutoffCost R t (a n) w φ
  let P := H.spherePast hR t
  have hNil (n : ℕ) : D n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have had := physicalRayCut_open_admitted hs hc.2.1.1 hc.2.1.2
    exact disjoint_left.mp hNo hc.2.2.1 (admittedRay_endpoint_mem_raySheet had).2
  have hI : (∫ q in P, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume) = 0 := by
    rcases hSide with hIn | hOut
    · exact H.actualNullAreaPartitionDivergence_integral_zero_one_chart hw hφ hK p (hSupp.trans hSrc)
        (H.upperPast_open _).measurableSet (hSupp.trans hIn)
    · exact H.actualNullAreaPartitionDivergence_zero_outside (hOut.mono_left hSupp)
  change (∀ n, IntegrableOn (cost n) (D n)) ∧
    HasSum (fun n => ∫ c in D n, cost n c)
      (∫ q in P, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume)
  constructor
  · intro n
    rw [hNil]
    exact integrableOn_empty
  · have hs : HasSum (fun _ : ℕ => (0:ℝ)) 0 := hasSum_zero
    simpa only [hNil,setIntegral_empty,hI] using hs

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCutoffFluxLabels_off_graph
