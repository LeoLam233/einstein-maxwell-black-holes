import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_TEST_L2_R3

/-! The compact flux-divergence identity needs only one
derivative of the physical current. This is the regularity of
the nonlinear law on large C^{2,α}, so no smoothing density
assumption enters its fixed-volume mean-zero target. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualFilling_same_chart_C1_compact_current
    (O : Opens SpaceModel) (χ : SpaceModel→ℝ) (J : Ix3→SpaceModel→ℝ)
    (CS : SmoothLocalTest O χ) (JC : ∀ i,ContDiffOn ℝ 1 (J i) O) :
    ∀ i,ContDiff ℝ 1 (χ*J i) ∧ HasCompactSupport (χ*J i) ∧ tsupport (χ*J i)⊆tsupport χ := by
  intro i
  let f := χ*J i
  have S : tsupport f⊆tsupport χ := tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,CS.2.1.of_isClosed_subset (isClosed_tsupport _) S,S⟩
  intro y
  by_cases h : y∈O
  · have χC : ContDiff ℝ 1 χ := CS.1.of_le (by simp)
    exact χC.contDiffAt.mul ((JC i).contDiffAt (O.isOpen.mem_nhds h))
  · have q : y∉tsupport χ := fun h'=>h (CS.2.2 h')
    exact contDiffAt_const.congr_of_eventuallyEq
      ((isClosed_tsupport χ).isOpen_compl.eventually_mem q |>.mono (fun z hz=>by
        change χ z*J i z=0
        rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]))

variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_true_C1_compact_divergence_in_original_volume
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : B) (O : Opens SpaceModel)
    (Ot : (O : Set SpaceModel)⊆(A.chart p).target)
    (χ : SpaceModel→ℝ) (J : Ix3→SpaceModel→ℝ)
    (CS : SmoothLocalTest O χ) (JC : ∀ i,ContDiffOn ℝ 1 (J i) O) :
    let F := actualFillingWrittenDiv (fun i=>χ*J i)
    Integrable (actualFillingPhysicalChartTest A p F) A.volume ∧
    (∫ x,actualFillingPhysicalChartTest A p F x ∂A.volume)=0 := by
  intro F
  have P := actualFilling_same_chart_C1_compact_current O χ J CS JC
  have dC (i : Ix3) : Continuous (chartDirectional (endUnitAxis i) (χ*J i)) :=
    (((P i).1.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const)
  have C : Continuous F := continuous_finsetSum _ (fun i _=>dC i)
  have dS (i : Ix3) : tsupport (chartDirectional (endUnitAxis i) (χ*J i))⊆tsupport χ :=
    (tsupport_fderiv_apply_subset ℝ (endUnitAxis i)).trans (P i).2.2
  have S : tsupport F⊆tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra yz
    apply hy
    change (∑ i,chartDirectional (endUnitAxis i) (χ * J i) y)=0
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun s=>yz (dS i s))
  have FC : HasCompactSupport F := CS.2.1.of_isClosed_subset (isClosed_tsupport _) S
  have SF := S.trans (CS.2.2.trans Ot)
  have I := actualFilling_physical_compact_probe_memLp A p F C FC SF
  refine ⟨I.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2),?_⟩
  have E := actualFilling_physical_chart_test_pairing A p F C SF (fun _=>1) measurable_const
  simp only [mul_one] at E
  rw [E]
  change (∫ y,∑ i,chartDirectional (endUnitAxis i) (χ*J i) y)=0
  rw [integral_finsetSum _ (fun i _=>(dC i).integrable_of_hasCompactSupport
    (CS.2.1.of_isClosed_subset (isClosed_tsupport _) (dS i)))]
  exact Finset.sum_eq_zero (fun i _=>actual_native_compact_directional_integral_zero
    (χ*J i) (P i).1 (P i).2.1 (endUnitAxis i))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_chart_C1_compact_current
#print axioms EMClassification.Tod4.actualFilling_true_C1_compact_divergence_in_original_volume