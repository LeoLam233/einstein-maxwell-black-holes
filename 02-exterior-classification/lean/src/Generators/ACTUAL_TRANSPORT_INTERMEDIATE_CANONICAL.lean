import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_CANONICAL_END_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Along a radial line in the true screen disk, the canonical
transported vector at a scaled launch is literally the transported
vector at the corresponding intermediate time on the unscaled
physical arc. Scaling changes the geodesic velocity, not K. -/
theorem ClassificationInput.generator_canonical_transport_reads_same_intermediate_arc
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (c : ℝ → GeneratorTransportState)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, (c t).1.1 ∈ (extChartAt STModel p).target ∧
      HasDerivAt c (generatorTransportVector (coordTensor H.g p) (c t)) t)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    H.generatorActualTransportEnd (generatorTransportOut p (generatorTransportScale r (c 0))) =
      generatorTransportOut p (generatorTransportScale r (c r)) := by
  let d := fun t => generatorTransportScale r (c (r*t))
  apply H.generatorActualTransportEnd_eq
  refine ⟨generatorTransportOut p ∘ d,?_,?_,?_⟩
  · change generatorTransportOut p (generatorTransportScale r (c (r*0))) = _
    rw [mul_zero]
  · change generatorTransportOut p (generatorTransportScale r (c (r*1))) = _
    rw [mul_one]
  · intro t ht
    have hT : r*t ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hr.1 ht.1, (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left ht.2 hr.1 : r*t ≤ r).trans hr.2⟩
    have hP : (d t).1.1 ∈ (extChartAt STModel p).target := (hc (r*t) hT).1
    exact H.generator_transportAt_of_true_written p hP
      (generator_transport_rescaled_arc_at _ c r t (hc (r*t) hT).2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.generator_canonical_transport_reads_same_intermediate_arc