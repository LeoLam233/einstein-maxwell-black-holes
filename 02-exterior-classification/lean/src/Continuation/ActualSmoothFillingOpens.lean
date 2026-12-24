import C30RLead14ActualStaticSeedR2
import TOD4_TOD5_GRAPH_ACTUAL_ONE_SMOOTH_COMPACT_ADM_ZERO_GIVES_ITS_OWN_NEARBY_TRUE_HOLDER_ZEROS_WITHOUT_AN_EXTRA_INVERSE_R5
import TOD4_TOD5_GRAPH_ACTUAL_THE_REAL_HOLDER_BRANCH_OF_THE_COMPACT_ADM_EQUATION_IS_SMOOTH_WITH_ITS_OWN_ORIGINAL_HEIGHT_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GEOMETRIC_CONTINUATION_LOCAL_CHART

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

def C30RLead14SmoothActualFilledMaximalHeight (A : ActualSpatialMetricAtlas B)
    (D : ActualFillingNativeADMAtlas A) (x₀ : B) (s : ℝ) : Prop :=
  ∃ u : B→ᵇℝ,ContMDiff CutModel RModel ∞ (u:B→ℝ) ∧ u x₀=0 ∧
    D.pressureAdmissible s u ∧ actualFillingCompactADMPhysicalResidual A D s u=0

theorem c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (S : ActualFillingC2RegisteredGraphData A) (s : ℝ) (u : B→ℝ)
    (G : S.G=D.metricAt s) (r : S.read=actualFillingNativeADMRead)
    (p : S.slope=actualFillingNativeGraphSlope A u) :
    S.residual=actualFillingCompactADMPhysicalResidual A D s u := by
  funext x
  rw [S.residual_reads_actual_written x x (A.memSource x),G,r,p] <;> rfl

set_option maxHeartbeats 0 in
/-- The original graph, local Holder branch, and improved smooth
solutions use one unchanged closed filling, one residual, and the
same genuine height. This consumes the archived local opening and
physical regularity roots rather than constructing a second solver. -/
theorem c30rLead14_actual_closed_filling_smooth_maximal_solvability_is_open
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=graphMinkowskiPair (J a) (J b))
    (x₀ : B) (s : ℝ) (P : C30RLead14SmoothActualFilledMaximalHeight A D x₀ s) :
    ∀ᶠ t in 𝓝 s,C30RLead14SmoothActualFilledMaximalHeight A D x₀ t := by
  obtain ⟨u,us,u0,p0,z0⟩ := P
  let α : ℝ := 1/2
  have α0 : 0<α := by norm_num [α]
  have α1 : α<1 := by norm_num [α]
  obtain ⟨N,T,v,Tr,vs,lim,zero⟩ :=
    actualFilling_one_smooth_original_ADM_zero_owns_nearby_true_unprojected_Holder_zeros
      A D he hq s x₀ u us u0 p0 (Lor s) z0 α α0 α1
  have Th (i : N) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source := by
    rw [Tr]
    exact hq i.val
  filter_upwards [zero] with t h
  have t2 : ContMDiff CutModel RModel 2 ((v t).val.1:B→ℝ) :=
    actualFilling_holder_carrier_is_same_physical_C2_height T α α0 Th x₀ (v t)
  have t2w (p : B) : ContDiffOn ℝ 2 (((v t).val.1:B→ℝ)∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp (t2.comp_contMDiffOn ((he p).of_le (by simp)))
  let W := D.registerSameHeight t (v t).val.1 t2w h.1
  have Wzero : W.residual=0 :=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual
      A D W t (v t).val.1 rfl rfl rfl).trans h.2
  have ts : ContMDiff CutModel RModel ∞ ((v t).val.1:B→ℝ) :=
    actualFilling_the_same_original_compact_ADM_Holder_zero_is_smooth_by_its_own_physical_flux
      A D hq T (fun i : N=>i.val) Tr α α0 α1 x₀ (v t) t h.1 t2w Wzero (Lor t)
  exact ⟨(v t).val.1,ts,(actualFilling_holder_domain_same_physical_reads T α x₀ (v t)).1,h.1,h.2⟩

set_option maxHeartbeats 0 in
theorem c30rLead14_same_static_filled_equation_starts_and_opens_its_smooth_maximal_solubility
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (x₀ : B) :
    C30RLead14SmoothActualFilledMaximalHeight A D x₀ 0 ∧
    ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s→
      ∀ᶠ t in 𝓝 s,C30RLead14SmoothActualFilledMaximalHeight A D x₀ t := by
  obtain ⟨p,S,g,r,u,z⟩ :=
    c30rLead14_the_original_zero_shift_static_metric_starts_its_real_registered_graph_equation A D time cross
  have z0 := c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual
    A D S 0 (fun _=>0) g r u
  exact ⟨⟨0,contMDiff_const,rfl,p,z0.symm.trans z⟩,
    fun s _=>c30rLead14_actual_closed_filling_smooth_maximal_solvability_is_open A D he hq Lor x₀ s⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_static_filled_equation_starts_and_opens_its_smooth_maximal_solubility
