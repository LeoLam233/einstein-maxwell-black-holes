import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_AFFINE_HORIZON_METRIC_PAYS_THE_REGULAR_SPRAY_AND_EVERY_CONTINUOUS_RADIAL_JACOBI_COEFFICIENT_WITHOUT_AN_EXTRA_GEOMETRIC_INPUT_R2
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_ADMITTED_AFFINE_SCREEN_IVP_RETURNS_THE_IDENTICAL_ORIGINAL_PHYSICAL_EXPONENTIAL_PHASE_AND_WRITTEN_POSITION_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SCREEN_CLOCK_JACOBI_WITHOUT_DUAL_INPUT
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- Original physical first-screen clock derivative, not the endpoint
of an unrelated test IVP. Pointwise curvature invariance comes from the
actual incoming radial line; no dual, smooth R operator, chosen
coordinate readback, extra metric jet, or chart transition is supplied. -/
theorem ClassificationInput.other_end_actual_true_physical_first_screen_clock_uses_its_native_radial_generator
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
    ∀ A:ActualChartIVP G O o,∀ l:ℝ→GeodesicState,∀ w:GeodesicState,∀ c:ℝ→GeodesicState,∀ K:ℝ→SpaceTimeModel,
      l 0∈A.domain → HasDerivAt l w 0 → c 0=l 0 →
      TrueGeodesicArc G O c (Icc (0:ℝ) 1) → ParallelAlong G c K → K 0≠0 →
      (∃ a:ℝ,w.1=a • K 0) → (∃ a:ℝ,covVariation G (l 0) w=a • K 0) →
      (∀ t∈Icc (0:ℝ) 1,∃ a:ℝ,-chartR G (c t).1 (K t) (c t).2 (c t).2=a • K t) →
      ∃ a:ℝ,HasDerivAt (fun s:ℝ => e (H.actualExpBase (phaseOut p (horizonActualAffinePhase z L (l s)))))
        (a • L (K 1)) 0 := by
  dsimp only
  intro A l w c K h0 hl hInit hc hK hNon hJ hU hRad
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z L
  let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
  let c':=A.unitArc (l 0)
  let R:=fun t:ℝ => horizonActualRadialCurvatureOperator G (c' t).1 (c' t).2
  obtain ⟨_,hSpr,hMet,hC,hS,hΓ,hB,hCont⟩ :=
    H.other_end_actual_affine_metric_pays_native_regular_spray_metric_and_radial_curvature_operator p z L
  have hc' : TrueGeodesicArc G O c' (Icc (0:ℝ) 1) :=
    fun t ht => A.unitArc_true h0 t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
  have hEq : EqOn c c' (Icc (0:ℝ) 1) := trueGeodesicArc_unique hSpr hc hc' (hInit.trans (A.unitArc_zero _).symm)
  have hK' : ParallelAlong G c' K := by
    intro t ht
    change HasDerivAt K (0-chartGamma G (c' t).1 (c' t).2 (K t)) t
    rw [←hEq ht]
    exact hK t ht
  have hR (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ∃ a:ℝ,R t (K t)=a • K t := by
    change ∃ a:ℝ,-chartR G (c' t).1 (K t) (c' t).2 (c' t).2=a • K t
    rw [←hEq ht]
    exact hRad t ht
  obtain ⟨a,ha⟩ := horizon_original_screen_clock_jacobi_radical_without_dual_input A hSpr hMet hS l w h0 hl K R
    hK' hNon hJ hU (fun t ht => hC _ (hc' t ht).1) (fun _ _ _ => rfl) hR (hCont c' hc') hΓ hB
  have hEll := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) ha
  change HasDerivAt (fun s:ℝ => L (A.exp (l s))) (L (a • K 1)) 0 at hEll
  rw [map_smul] at hEll
  refine ⟨a,(hEll.const_add z).congr_of_eventuallyEq ?_⟩
  filter_upwards [hl.continuousAt.preimage_mem_nhds (A.domain_open.mem_nhds h0)] with s hs
  exact (H.other_end_actual_original_exp_is_identically_the_same_affine_ivp_on_its_admitted_domain
    p z o L A (l s) hs).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_physical_first_screen_clock_uses_its_native_radial_generator
