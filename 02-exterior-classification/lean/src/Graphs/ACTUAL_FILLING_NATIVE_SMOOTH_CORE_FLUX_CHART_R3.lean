import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_AE_FROM_GLOBAL
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FLUX_PHYSICAL_PROBE_R2

/-! A weak-core written gradient is compared to ordinary chart
derivatives only on the chart carrying the compact test. Finite
reindexing matches the physical energy's placement of test and
height derivatives without adding matrix symmetry as a premise. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [Fintype ι]

theorem actualFilling_native_core_flux_probe_reads_same_smooth_gradient
    (A : ActualSpatialMetricAtlas B) (p : ι→B) (k : ι)
    (β : ι→B→ℝ) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty)
    (Ks : K⊆(A.chart (p k)).source)
    (O : Opens SpaceModel) (OK : (O:Set SpaceModel)⊆(A.chart (p k)) '' K)
    (b0 : ∀ y∈O,β k ((A.chart (p k)).symm y)≠0)
    (u : B→ℝ) (W : B→ActualFillingGradientSlots ι)
    (Wagree : W=ᵐ[A.volume] actualFillingWeightedGradient (fun j=>A.chart (p j)) β u)
    (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ)
    (c : Ix3→Ix3→SpaceModel→ℝ) :
    let e := A.chart (p k)
    let g := fun j y=>W (e.symm y) (k,j)/β k (e.symm y)
    (∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ y)*g j y)=
      ∫ y,∑ i : Ix3,∑ j : Ix3,
        (c i j y*chartDirectional (endUnitAxis j) (u∘e.symm) y)*
          chartDirectional (endUnitAxis i) φ y := by
  classical
  intro e g
  have Ot : (O:Set SpaceModel)⊆e.target := fun y hy=>by
    obtain ⟨x,hx,rfl⟩ := OK hy
    exact e.map_source (Ks hx)
  have aeW := actualFilling_physical_compact_chart_preserves_ae_eq A (p k) K Kc Kn Ks
    W _ Wagree
  have mK : MeasurableSet (e '' K) :=
    nullArea_regular_image_borel e Kc.isClosed.measurableSet Ks
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' mK).mp aeW] with y hW
  by_cases hy : y∈O
  · have H (j : Ix3) : g j y=chartDirectional (endUnitAxis j) (u∘e.symm) y := by
      have Eq := hW (OK hy)
      change W (e.symm y)=actualFillingWeightedGradient (fun j=>A.chart (p j)) β u (e.symm y) at Eq
      change W (e.symm y) (k,j)/β k (e.symm y)=_
      rw [Eq]
      change (β k (e.symm y)*actualFillingChartGradient e u (e.symm y) j)/
        β k (e.symm y)=_
      rw [mul_div_cancel_left₀ _ (b0 y hy)]
      unfold actualFillingChartGradient
      rw [ite_eq_left (e.map_target (Ot hy)),e.right_inv (Ot hy)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [H]
    ring
  · have z (i : Ix3) : chartDirectional (endUnitAxis i) φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun hy'=>hy ((T.directional (endUnitAxis i)).2.2 hy'))
    simp only [z,mul_zero,zero_mul,Finset.sum_const_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_core_flux_probe_reads_same_smooth_gradient