import TOD6_OTHER_END_ACTUAL_THE_DIFFERENTIAL_OF_A_DEFINING_SCALAR_THAT_ANNIHILATES_THE_ORIGINAL_SPACELIKE_CUT_JET_AND_READS_ONE_ON_ITS_CHOSEN_NULL_HAS_SPACELIKE_KERNEL_ON_EVERY_NONZERO_DIRECTION
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_EMBEDDED_SPACELIKE_CUT_OWNS_ITS_TRUE_SMOOTH_WRITTEN_CHART_WITH_POSITIVE_TANGENT_METRIC_AND_THE_ENTIRE_ACTUAL_AMBIENT_RANGE_GERM_IN_EVERY_SMALL_SOURCE_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_CUT_DEFINING_FUNCTION_R7
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_original_spacelike_cut_has_an_exact_normalized_defining_covector_whose_entire_nonzero_kernel_is_spacelike
    (H:ClassificationInput (M:=M) (S:=S)) (x:S) (k:SpaceTimeModel)
    (hk:k≠0) (hn:let p:=H.cut.inclusion x;chartB (coordTensor H.g p) (extChartAt STModel p p) k k=0):
    let p:=H.cut.inclusion x
    let d:=extChartAt STModel p
    ∃ ρ:SpaceTimeModel→ℝ,ρ (d p)=0 ∧ ContDiffAt ℝ ∞ ρ (d p) ∧ fderiv ℝ ρ (d p) k=1 ∧
      (∀ᶠ y in 𝓝 (d p),ρ y=0 ↔ d.symm y∈range H.cut.inclusion) ∧
      ∀ v:SpaceTimeModel,v≠0 → fderiv ℝ ρ (d p) v=0 → 0<chartB (coordTensor H.g p) (d p) v v:=by
  let p:=H.cut.inclusion x
  let d:=extChartAt STModel p
  let e:=extChartAt CutModel x
  let c:=fun z:SpaceModel=>d (H.cut.inclusion (e.symm z))
  let a:=e x
  let J:=fderiv ℝ c a
  let B:=chartB (coordTensor H.g p) (d p)
  obtain ⟨h0,hc,hS,hF,hAll⟩:=H.other_end_actual_original_spacelike_cut_owns_its_same_regular_written_chart_and_the_exact_local_range_in_every_source_neighborhood x
  have hz:∀ v:SpaceModel,v≠0 → 0<B (J v) (J v):=hS
  have hJi:Injective J:=by
    intro v w he
    apply sub_eq_zero.mp
    by_contra h
    have hh:=hz (v-w) h
    have h0':J (v-w)=0:=by rw [map_sub,he,sub_self]
    simp [h0'] at hh
  have tr:∀ v:SpaceModel,J v≠k:=by
    intro v hv
    by_cases h:v=0
    · apply hk
      simpa only [h,map_zero] using hv.symm
    · have hh:=hz v h
      rw [hv] at hh
      exact (ne_of_gt hh) hn
  have hdim:Module.finrank ℝ (SpaceModel×ℝ)=Module.finrank ℝ SpaceTimeModel:=by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨ρ,hR,hC,hd,hO,hI⟩:=other_end_actual_transverse_immersion_produces_cut_defining_function c a hc k hJi tr hdim
  have hCa:c a=d p:=h0
  rw [hCa] at hR hC hd hI
  have annih : ∀ v:SpaceModel,fderiv ℝ ρ (d p) (J v)=0:=by
    have dh:HasFDerivAt ρ (fderiv ℝ ρ (d p)) (c a):=hCa.symm ▸ (hC.differentiableAt (by simp)).hasFDerivAt
    have Hchain:=dh.comp a (hc.differentiableAt (by simp)).hasFDerivAt
    have hEq:ρ ∘ c=ᶠ[𝓝 a](fun _:SpaceModel=>(0:ℝ)):=hO
    have hEqD:=Hchain.unique ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq hEq)
    intro v
    exact DFunLike.congr_fun hEqD v
  have kernel:=a_covector_normalized_on_a_chosen_transverse_column_annihilating_the_actual_spacelike_cut_jet_has_a_positive_metric_on_its_whole_nonzero_kernel
    J hJi k tr hdim (fderiv ℝ ρ (d p)) hd annih (fun v w=>B v w) hz
  refine ⟨ρ,hR,hC,hd,?_,kernel⟩
  let A:Set SpaceModel:={z | ρ (c z)=0}
  let U:Set SpaceModel:={z | d.symm (c z)∈range H.cut.inclusion}
  have hA:A∈𝓝 a:=hO
  have hU:U∈𝓝 a:=hF
  filter_upwards [hAll A hA,hI U hU] with y hy hx'
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩:=hx' he
    exact hz
  · intro hY
    obtain ⟨z,hz,rfl⟩:=hy hY
    exact hz
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_spacelike_cut_has_an_exact_normalized_defining_covector_whose_entire_nonzero_kernel_is_spacelike
