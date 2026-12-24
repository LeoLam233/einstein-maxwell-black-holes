import TOD6_HORIZON_UPPER_GRAPH_FULL_TEST_FLUX_R3
import TOD6_HORIZON_SUPPORT_CENTRAL_SCREEN_CONTINUOUS_R4
import TOD6_HORIZON_PARAMETER_RECTANGLE_BELOW
import TOD6_HORIZON_SUPPORT_PROJECTED_BASE_GERM_R3
import TOD6_ACTUAL_HORIZON_SIGNED_WEIGHT_ON_RECTANGLE_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The true recurrent-horizon upper support solves the graph equation
for all compact tests with sufficiently small base support, on the same
physical metric and same exponential immersion selected by recurrence. -/
theorem actual_horizon_upper_graph_local_weak_zero
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) (hz : z ∈ O)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hT : chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0)
    (U V T K' U' V' : SpaceTimeModel)
    (hGram : HorizonScreenGram (chartB (coordTensor H.g p) z) T K' U' V')
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (h₀ : (0 : SpaceModel) ∈ Ω)
    (e : OpenPartialHomeomorph SpaceModel SpaceModel) (he₀ : (0 : SpaceModel) ∈ e.source)
    (heZ : e 0 = 0) :
    let G := coordTensor H.g p
    let W := fun y => A.exp (z,horizonScreenParameterCLM K' U' V' y)
    let j := fun y => A.exp (z,horizonScreenParameterCLM 0 U V y)
    let W' := fun y => L.symm (W y-z)
    let G' := nullFluxBoxMetric G z L
    let J := fluxBoxFrame 1 (by norm_num)
    let height := (fun c => W' c 0) ∘ e.symm
    let X := fun y : SpaceModel => J (height y,y)
    (∀ x ∈ Ω, (z,horizonScreenParameterCLM 0 U V x) ∈ A.domain ∧
      (z,horizonScreenParameterCLM K' U' V' x) ∈ A.domain ∧
      ∀ a b, immersionMetric G W x a b = immersionMetric G j x a b) →
    (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ W' →
    ∃ δ > 0, ∀ φ : SpaceTimeModel → ℝ, ContDiff ℝ (1+1) φ →
      nullAreaGraphProjection '' tsupport φ ⊆ ball 0 δ →
      (∫ x, nullAreaGraphFluxDensity height (chartVolumeDensity G' ∘ X)
        (fun y => J.symm (chartGradient G' φ (X y))) x) = 0 := by
  dsimp only
  intro hTrue he
  let G := coordTensor H.g p
  let P := horizonScreenParameterCLM K' U' V'
  let W := fun y => A.exp (z,P y)
  let W' := fun y => L.symm (W y-z)
  let G' := nullFluxBoxMetric G z L
  let F := nullAreaGraphProjection ∘ W'
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  let gW := fun x i j => immersionMetric G' W' x (Q i) (Q j)
  let Δ := fun x => rayGramDet (gW x 1 1) (gW x 1 2) (gW x 2 2)
  let κ := fun x => chartB G' (W' x) (eAxis 0) (fderiv ℝ W' x (Q 0))
  obtain ⟨R,hR,w,hWeight⟩ := H.actual_horizon_signed_weight_on_rectangle p A hO hz L hT
    U V T K' U' V' hGram Ω hΩ h₀ hTrue
  obtain ⟨_,hC,hInj⟩ := horizon_actual_upper_surface_oriented_projection A L
    (chartB_symm H.g H.lorentz p z) hT T K' U' V' hGram
  have hDS : ∀ᶠ x : SpaceModel in 𝓝 0, x ∈ e.source ∧ (fderiv ℝ F x).det ≠ 0 :=
    (e.open_source.eventually_mem he₀).and (horizon_upper_graph_det_nonzero_near W' hC hInj)
  obtain ⟨r,hr,hRect⟩ := horizon_parameter_rectangle_below _ hDS hR
  let B := closedBall (0 : LabelPlane) r
  let S₀ := rayParameterFrame.symm ⁻¹' (Icc (-r) r ×ˢ B)
  have hRead (x : SpaceModel) (hx : x ∈ S₀) :
      x ∈ Ω ∧ κ x ≠ 0 ∧ 0 < Δ x ∧ (∀ i, gW x 0 i = 0) ∧
        (|κ x| / κ x)*Real.sqrt (Δ x) = w (rayParameterFrame.symm x).2 := by
    let q := rayParameterFrame.symm x
    have hq : q.1 ∈ Icc (-R) R := Icc_subset_Icc (neg_le_neg hr.2.le) hr.2.le hx.1
    have hy : q.2 ∈ closedBall (0 : LabelPlane) R := closedBall_subset_closedBall hr.2.le hx.2
    simpa only [q,rayParameterFrame.apply_symm_apply] using hWeight q.1 hq q.2 hy
  have hJet (x : SpaceModel) (hx : x ∈ S₀) :=
    H.actual_horizon_upper_parameter_affine_metric_jet p A hO L P x (hTrue x (hRead x hx).1).2.1
  have hWc : ContinuousOn w B := by
    have hAt (y : LabelPlane) (hy : y ∈ B) : rayParameterFrame (0,y) ∈ S₀ := by
      have ht : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.1.le,hr.1.le⟩
      simpa only [S₀,mem_preimage,ContinuousLinearEquiv.symm_apply_apply,mem_prod] using And.intro ht hy
    obtain ⟨hκ,hΔ⟩ := horizon_support_central_screen_continuous G' W' (Q 1) (Q 2) (Q 0)
      (r:=r) (fun y hy => ⟨(hJet _ (hAt y hy)).1,(hJet _ (hAt y hy)).2.2.1⟩)
    exact horizon_parameter_weight_continuous κ Δ w hκ hΔ
      (fun y hy => (hRead _ (hAt y hy)).2.1)
      (fun y hy => by simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (hRead _ (hAt y hy)).2.2.2.2)
  let s := r/2
  have hs : 0 < s := half_pos hr.1
  have hsr : s < r := half_lt_self hr.1
  obtain ⟨δ,hδ,hBase⟩ := Metric.mem_nhds_iff.mp (horizon_support_projection_contains_base_germ W' e he he₀ heZ hs)
  refine ⟨δ,hδ,?_⟩
  intro φ hφ hSupp
  apply horizon_upper_graph_full_test_flux_zero G' W' e he φ hφ hs hsr w hWc
  · intro x hx
    have hd := hRect (rayParameterFrame.symm x).1 hx.1 (rayParameterFrame.symm x).2 hx.2
    rw [rayParameterFrame.apply_symm_apply] at hd
    exact ⟨hd.1,(hJet x hx).1,hd.2⟩
  · exact fun x hx => (hJet x hx).2
  · intro x hx
    obtain ⟨_,hk,hD,hNull,hWeight'⟩ := hRead x hx
    exact ⟨hNull,hk,hD.le,hWeight'⟩
  · exact hSupp.trans hBase

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_upper_graph_local_weak_zero