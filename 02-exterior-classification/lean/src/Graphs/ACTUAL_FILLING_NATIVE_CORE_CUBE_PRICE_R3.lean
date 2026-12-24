import TOD4_GRAPH_ACTUAL_FILLING_LOCAL_PHYSICAL_H1_PRICE_R4

/-! The one common physical graph energy controls, uniformly
over the whole smooth native family, all three written energies
used by real cube approximation of one localized chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

theorem actualFilling_native_written_chart_family_one_uniform_energy
    {I : Type*} (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty)
    (Ks : K⊆(A.chart (p k)).source) (KK : tsupport (β k)⊆K)
    (u : I→B→ℝ) (U : ∀ i,ContMDiff CutModel 𝓘(ℝ) ∞ (u i))
    (L : ℝ) (L0 : 0≤L)
    (bound : ∀ j,let W := actualFillingWeightedGradient (fun k=>A.chart (p k)) β (u j)
      (∫ x,(u j x)^2 ∂A.volume)+(∫ x,‖W x‖^2 ∂A.volume)≤L) :
    let f := fun j=>actualFillingWriteCompactChart (A.chart (p k)) (β k*u j)
    (∀ j,ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j)) ∧
    ∃ C≥0,∀ j,
      (∫ x,(chartDirectional (endUnitAxis 0) (f j) x)^2)+
      (∫ x,(chartDirectional (endUnitAxis 1) (f j) x)^2)+
      (∫ x,(chartDirectional (endUnitAxis 2) (f j) x)^2)≤C := by
  intro f
  have R (j : I) : ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) := by
    have V : tsupport (β k*u j)⊆K := tsupport_mul_subset_left.trans KK
    have H := actualFilling_written_compact_chart_same_smooth (A.chart (p k)) (he k) (β k*u j)
      ((βC k).mul (U j)) (Kc.of_isClosed_subset (isClosed_tsupport _) V) (V.trans Ks)
    exact ⟨H.1,H.2.1⟩
  refine ⟨R,?_⟩
  classical
  choose m hm b hb P using (fun i : Ix3=>
    actualFilling_physical_common_localized_core_gradient_integral A p he β βC βS k i K Kc Kn Ks KK)
  let C := fun i=>(2*L+2*(b i)^2*L)/m i
  have C0 (i : Ix3) : 0≤C i := div_nonneg (by positivity) (hm i).le
  have E (i : Ix3) (j : I) : (∫ x,(chartDirectional (endUnitAxis i) (f j) x)^2)≤C i := by
    let W := actualFillingWeightedGradient (fun k=>A.chart (p k)) β (u j)
    have nU : 0≤(∫ x,(u j x)^2 ∂A.volume) := integral_nonneg (fun _=>sq_nonneg _)
    have nG : 0≤(∫ x,‖W x‖^2 ∂A.volume) := integral_nonneg (fun _=>sq_nonneg _)
    have uB : (∫ x,(u j x)^2 ∂A.volume)≤L := (le_add_of_nonneg_right nG).trans (bound j)
    have gB : (∫ x,‖W x‖^2 ∂A.volume)≤L := (le_add_of_nonneg_left nU).trans (bound j)
    apply (le_div_iff₀ (hm i)).mpr
    rw [mul_comm _ (m i)]
    exact (P i (u j) (U j)).trans (add_le_add (mul_le_mul_of_nonneg_left gB (by norm_num))
      (mul_le_mul_of_nonneg_left uB (by positivity)))
  exact ⟨C 0+C 1+C 2,add_nonneg (add_nonneg (C0 0) (C0 1)) (C0 2),
    fun j=>add_le_add (add_le_add (E 0 j) (E 1 j)) (E 2 j)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_written_chart_family_one_uniform_energy