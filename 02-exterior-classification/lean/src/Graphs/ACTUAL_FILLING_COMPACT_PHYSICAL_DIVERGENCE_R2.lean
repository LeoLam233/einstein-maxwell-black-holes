import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_TEST_PAIRING_R4
import integration_tod3.SpinActualNativeGreenIntegral

/-! Integrating one genuine compact written current on the
same closed filling costs no boundary term. Normalization uses
the original physical density of that chart, not flat orbit volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

def actualFillingWrittenDiv (J : Ix3→SpaceModel→ℝ) (y : SpaceModel) : ℝ :=
  ∑ i,chartDirectional (endUnitAxis i) (J i) y

theorem actualFilling_written_local_current_compact_cutoff
    (O : Opens SpaceModel) (χ : SpaceModel→ℝ) (J : Ix3→SpaceModel→ℝ)
    (CS : SmoothLocalTest O χ)
    (JC : ∀ i,ContDiffOn ℝ ∞ (J i) O) :
    ∀ i,SmoothLocalTest O (χ*J i) := by
  intro i
  let f := χ*J i
  have S : tsupport f⊆tsupport χ := tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,CS.2.1.of_isClosed_subset (isClosed_tsupport _) S,S.trans CS.2.2⟩
  intro y
  by_cases h : y∈O
  · exact CS.1.contDiffAt.mul ((JC i).contDiffAt (O.isOpen.mem_nhds h))
  · have q : y∉tsupport χ := fun h'=>h (CS.2.2 h')
    exact contDiffAt_const.congr_of_eventuallyEq
      ((isClosed_tsupport χ).isOpen_compl.eventually_mem q |>.mono (fun z hz=>by
        change χ z*J i z=0
        rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]))

theorem actualFilling_true_compact_divergence_in_original_volume
    (A : ActualSpatialMetricAtlas B) (p : B) (O : Opens SpaceModel)
    (Ot : (O : Set SpaceModel)⊆(A.chart p).target)
    (χ : SpaceModel→ℝ) (J : Ix3→SpaceModel→ℝ)
    (CS : SmoothLocalTest O χ) (JC : ∀ i,ContDiffOn ℝ ∞ (J i) O) :
    let F := actualFillingWrittenDiv (fun i=>χ*J i)
    (∫ x,actualFillingPhysicalChartTest A p F x ∂A.volume)=0 := by
  intro F
  have P := actualFilling_written_local_current_compact_cutoff O χ J CS JC
  have pd (i : Ix3) := (P i).directional (endUnitAxis i)
  have C : Continuous F := continuous_finsetSum _ (fun i _=>(pd i).1.continuous)
  have H : tsupport F⊆tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra yz
    apply hy
    change (∑ i,chartDirectional (endUnitAxis i) (χ * J i) y)=0
    apply Finset.sum_eq_zero
    intro i _
    apply image_eq_zero_of_notMem_tsupport
    have pS : tsupport (χ*J i)⊆tsupport χ := tsupport_mul_subset_left
    exact fun s=>yz (pS (tsupport_fderiv_apply_subset ℝ (endUnitAxis i) s))
  have S := H.trans (CS.2.2.trans Ot)
  have E := actualFilling_physical_chart_test_pairing A p F C S (fun _=>1) measurable_const
  simp only [mul_one] at E
  rw [E]
  change (∫ y,∑ i,chartDirectional (endUnitAxis i) (χ*J i) y)=0
  rw [integral_finsetSum _ (fun i _=>(pd i).1.continuous.integrable_of_hasCompactSupport (pd i).2.1)]
  apply Finset.sum_eq_zero
  intro i _
  exact actual_native_compact_directional_integral_zero (χ*J i) ((P i).1.of_le (by simp))
    (P i).2.1 (endUnitAxis i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_compact_divergence_in_original_volume