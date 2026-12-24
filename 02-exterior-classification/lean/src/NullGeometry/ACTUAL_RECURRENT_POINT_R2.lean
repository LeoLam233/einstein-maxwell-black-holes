import TOD6_ACTUAL_OPEN_RETURNS
import TOD6_RECURRENCE_ONE_CHART_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- If the actual limiting wave distribution has nonempty support,
the original time-one stationary isometry has a true recurrent point
there. Only one genuine coordinate chart is needed for shrinking. -/
theorem actualNullAreaSupport_recurrent_point {V : Set M} (hVopen : IsOpen V)
    (hV : ∀ t : ℝ, MapsTo (H.flow.eval t) V V) {C : ℝ}
    (hCap : let P := chronoPast H.g H.timeDirection H.saturatedEnd
      ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V → (∀ x, φ x ∈ Icc (0:ℝ) 1) → H.actualNullAreaDistribution P φ ∈ Icc (0:ℝ) C)
    (hNonempty : let P := chronoPast H.g H.timeDirection H.saturatedEnd
      (H.actualNullAreaSupport P V).Nonempty) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    ∃ x ∈ H.actualNullAreaSupport P V, ∃ N : ℕ → ℕ, (∀ n, n < N n) ∧
      Tendsto (fun n => H.flow.eval (N n : ℝ) x) atTop (𝓝 x) := by
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let Z := H.actualNullAreaSupport P V
  obtain ⟨x,hx⟩ := hNonempty
  let e := extChartAt STModel x
  let O := V ∩ e.source
  let G := H.flow.eval 1
  have hO : IsOpen O := hVopen.inter (isOpen_extChartAt_source x)
  have hMeet : (O ∩ Z).Nonempty := ⟨x,⟨hx.1,mem_extChartAt_source x⟩,hx⟩
  have hClosed : IsClosed ((Subtype.val : O → M) ⁻¹' Z) := by
    let i : O → V := fun q => ⟨q.val,q.property.1⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    exact (H.actualNullAreaSupport_relatively_closed P V).preimage hi
  have he : ContinuousOn e O := (continuousOn_extChartAt x).mono inter_subset_right
  have hSrc : O ⊆ e.source := inter_subset_right
  have hd : ContinuousOn e.symm (e '' O) := (continuousOn_extChartAt_symm x).mono (fun _
      ⟨q,hq,hEq⟩ => hEq ▸ e.map_source (hSrc hq))
  have hInv : LeftInvOn e.symm e O := fun _ h => e.left_inv (hSrc h)
  have hShrink (U : Set M) (hU : IsOpen U) (hUO : U ⊆ O) (y : M) (hy : y ∈ U)
      (ε : ℝ) (hε : ε > 0) :
      ∃ W, IsOpen W ∧ y ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      ∀ a ∈ closure W, ∀ b ∈ closure W, dist (e a) (e b) ≤ ε := by
    let U' := U ∩ e ⁻¹' Metric.ball (e y) (ε/3)
    have hU' : IsOpen U' := (he.mono hUO).isOpen_inter_preimage hU isOpen_ball
    have hyU' : y ∈ U' := ⟨hy,Metric.mem_ball_self (by positivity)⟩
    obtain ⟨K,hK,hyK,hKU⟩ := exists_compact_subset hU' hyU'
    have hClos : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
    refine ⟨interior K,isOpen_interior,hyK,hK.of_isClosed_subset isClosed_closure hClos,
      hClos.trans (hKU.trans inter_subset_left),?_⟩
    intro a ha b hb
    have ha' : dist (e a) (e y) < ε/3 := (hKU (hClos ha)).2
    have hb' : dist (e b) (e y) < ε/3 := (hKU (hClos hb)).2
    have hTri := dist_triangle_right (e a) (e b) (e y)
    linarith only [ha',hb',hTri,hε]
  have hRet (U : Set M) (hU : IsOpen U) (hUO : U ⊆ O) (hUZ : (U ∩ Z).Nonempty) (n : ℕ) :
      ∃ m > n, ∃ y ∈ U ∩ Z, (G^[m]) y ∈ U := by
    obtain ⟨m,hm,y,hy,hR⟩ := H.actualNullAreaSupport_open_returns hV hU
      (hUO.trans inter_subset_left) hCap hUZ n
    exact ⟨m,hm,y,hy,(H.actualTimeOne_iterate m y).symm ▸ hR⟩
  obtain ⟨q,hq,N,hN,hr⟩ := horizon_recurrence_one_chart G (H.actualStationaryHomeomorph 1).continuous
    e e.symm hO hClosed hMeet he hd hInv hShrink hRet
  refine ⟨q,hq.2,N,hN,?_⟩
  simpa only [G,H.actualTimeOne_iterate] using hr

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_recurrent_point
