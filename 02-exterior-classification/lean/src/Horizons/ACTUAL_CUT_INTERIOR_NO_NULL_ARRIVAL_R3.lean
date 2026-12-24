import TOD6_HORIZON_GENERATOR_ACTUAL_SPACELIKE_ENDPOINT_TIMELIKE
import TOD6_HORIZON_GENERATOR_ACTUAL_NULL_SPACELIKE_DERIVATIVE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_CUT_CLOSURE_ACHRONAL_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true short future-null arc in the original cut closure
cannot end at a spacelike interior point of the same cut. The
test variations are actual original-cut points in its chart. -/
theorem ClassificationInput.original_cut_closure_no_null_into_actual_interior
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r)
    (hXcl : (extChartAt STModel p).symm x ∈ closure (range H.cut.inclusion))
    (f : SpaceModel → SpaceTimeModel) (J : SpaceModel →L[ℝ] SpaceTimeModel)
    (hf : HasFDerivAt f J 0)
    (hy : f 0 ∈ ball z B.r) (hxy : f 0 ≠ x)
    (hfCut : ∀ᶠ q in 𝓝 (0:SpaceModel), (extChartAt STModel p).symm (f q) ∈ range H.cut.inclusion)
    (hRoom : ∀ᶠ q in 𝓝 (0:SpaceModel), f q ∈ (extChartAt STModel p).target)
    (hXRoom : x ∈ (extChartAt STModel p).target)
    (hNull : B.world x (f 0) = 0)
    (hTipNull : chartB (coordTensor H.g p) (f 0) (B.tip x (f 0)) (B.tip x (f 0)) = 0)
    (hFuture : chartB (coordTensor H.g p) (f 0) (B.tip x (f 0)) (writtenTime H.timeDirection p (f 0)) < 0)
    (hCont : ContinuousAt (writtenTime H.timeDirection p) (f 0))
    (hPos : ∀ v : SpaceModel, v ≠ 0 →
      0 < chartB (coordTensor H.g p) (f 0) (J v) (J v)) : False := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let k := B.tip x (f 0)
  have hk : k ≠ 0 := by
    intro he
    change chartB G (f 0) k (writtenTime H.timeDirection p (f 0)) < 0 at hFuture
    rw [he,map_zero,zero_apply] at hFuture
    exact (lt_irrefl _ hFuture)
  obtain ⟨v,hv⟩ := horizon_null_covector_nonzero_on_actual_spacelike_derivative
    (chartB G (f 0)) J k (writtenTime H.timeDirection p (f 0)) hk hTipNull hFuture.ne hPos
  let a := fun s : ℝ => f (s • v)
  have ha : HasDerivAt a (J v) 0 := by
    have hS := (hasDerivAt_id' (0:ℝ)).smul_const v
    simpa only [a,Function.comp_def,zero_smul,one_smul] using hf.comp_hasDerivAt_of_eq 0 hS (by simp)
  have ha0 : a 0 = f 0 := by simp only [a,zero_smul]
  have hS : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 (0:SpaceModel)) := by
    have hcS : Continuous (fun s : ℝ => s • v) := continuous_id.smul continuous_const
    have hc0 : ContinuousAt (fun s : ℝ => s • v) 0 := hcS.continuousAt
    simpa only [zero_smul] using hc0.tendsto
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), e.symm (a s) ∈ range H.cut.inclusion ∧
      a s ∈ e.target ∧ a s ≠ x := by
    have hNE : a 0 ∈ ({x} : Set SpaceTimeModel)ᶜ := by simpa only [ha0,mem_compl_iff,mem_singleton_iff] using hxy
    filter_upwards [hS.eventually hfCut,hS.eventually hRoom,
      ha.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hNE)] with s hs ht hu
    exact ⟨hs,ht,hu⟩
  obtain ⟨s,hs,hTim⟩ := horizon_generator_actual_spacelike_endpoint_yields_timelike H.g H.timeDirection p ho B C
    hx a (J v) ha (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0])
    (show {s | e.symm (a s) ∈ range H.cut.inclusion ∧ a s ∈ e.target ∧ a s ≠ x} ∈ 𝓝 0 from hn)
  have hNe : e.symm x ≠ e.symm (a s) := by
    intro hh
    have he := congrArg e hh
    rw [e.right_inv hXRoom,e.right_inv hs.2.1] at he
    exact hs.2.2 he.symm
  exact H.actual_original_cut_closure_achronal hXcl (subset_closure hs.1) hNe
    (Relation.TransGen.single hTim)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_closure_no_null_into_actual_interior
