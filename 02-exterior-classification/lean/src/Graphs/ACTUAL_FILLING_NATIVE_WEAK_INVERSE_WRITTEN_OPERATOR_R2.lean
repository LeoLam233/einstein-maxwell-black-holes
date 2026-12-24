import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WEAK_INVERSE_R10

/-! Expose the same native inverse in the Hilbert weak form required by
the local physical-chart regularity theorem. The gradient multiplier
is precisely the measurable finite chart block of that one inverse. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [PreconnectedSpace B] [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 2100000 in
theorem actualFilling_native_weak_inverse_with_same_written_multiplier
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (BC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source) (one : ∀ y,∑ j,(β j y)^2=1)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ)
    (Sm : ∀ k,MeasurableSet (S k)) (aM : ∀ k i j,Measurable (fun x=>a x k i j))
    (κ K : ℝ) (κ₀ : 0<κ) (κK : κ≤K)
    (ab : ∀ x k,x∈S k→∀ i j,|a x k i j|≤K)
    (aE : ∀ x k,x∈S k→∀ v : Ix3→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,a x k i j*v j*v i) :
    let μ := A.volume
    let βC := fun j=>(BC j).continuous
    let D := actualFillingNativeSmoothVariationalCore μ (fun j=>A.chart (p j)) he β βC βS
    let P := fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x)
    ∃ V : Lp (ActualFillingGradientSlots ι) 2 μ→L[ℝ] Lp (ActualFillingGradientSlots ι) 2 μ,
      ∃ R : Lp ℝ 2 μ→L[ℝ] StationaryGraphCompleted D,
        (∀ v : Lp (ActualFillingGradientSlots ι) 2 μ,
          (V v : B→ActualFillingGradientSlots ι)=ᵐ[μ] fun x=>P x (v x)) ∧
        ∀ f w,
          (∀ v : StationaryGraphCompleted D,
            inner ℝ (V (stationaryGraphCompleteGradient D w))
              (stationaryGraphCompleteGradient D v) =
              -inner ℝ f (stationaryGraphCompleteScalar D v)) ↔ w=R f := by
  classical
  intro μ βC D P
  obtain ⟨R,hR⟩ := actualFilling_native_weak_inverse_all_same_physical_loads A p he β BC βS one
    S a Sm aM κ K κ₀ κK ab aE
  let M := K*∑ j : ι,∑ i : Ix3,∑ l : Ix3,‖actualFillingBlockRank j i l‖
  obtain ⟨M₀,Pa,Pb,_⟩ := actualFilling_chart_block_measured_uniform μ S a Sm aM κ K κ₀ κK ab aE
  let V := stationaryGraphL2Coefficient μ P Pa M M₀ Pb
  let read := stationaryGraphL2Coefficient_ae_read μ P Pa M M₀ Pb
  refine ⟨V,R,read,?_⟩
  intro f u
  have E (v : StationaryGraphCompleted D) :
      inner ℝ (V (stationaryGraphCompleteGradient D u)) (stationaryGraphCompleteGradient D v)=
        (∫ x,inner ℝ (P x (stationaryGraphCompleteGradient D u x))
            (stationaryGraphCompleteGradient D v x) ∂μ) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [read (stationaryGraphCompleteGradient D u)] with x hx
    rw [hx]
  simpa only [E,MeasureTheory.L2.inner_def] using hR f u

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_weak_inverse_with_same_written_multiplier
