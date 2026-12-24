import TOD6_ACTUAL_INTERPOLATED_GRAPH_JOINT_BOX
import TOD6_HORIZON_ACTUAL_PHYSICAL_GRAPH_CONTACT_R2
import TOD6_HORIZON_ACTUAL_GRAPH_GAP_LIPSCHITZ_GERM_R3
import TOD6_HORIZON_PHYSICAL_PAIR_REGULAR_SLOPE_R2
import TOD6_ACTUAL_RECURRENT_DISTRIBUTION_SUPPORT_PAIR_SIGNS_R5

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- At an actual escaping recurrent point, the same physical
null upper graph and past graph touch and therefore agree. This
contradicts that point belonging to the original area support. -/
theorem actual_recurrent_horizon_not_nullAreaSupport
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {p : M} (hp : p ∈ H.HplusClosed) (hpU : p ∈ H.rayRegion R)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hRec : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    p ∉ H.actualNullAreaSupport (chronoPast H.g H.timeDirection H.saturatedEnd) (H.rayRegion R) := by
  intro hSupp
  obtain ⟨L,b,w,C,hb,hb₀,hw,hw₀,hT,hSide,hSep,r₀,hr₀,hSign⟩ :=
    H.actual_recurrent_distribution_support_pair_signs (x₀:=x₀) xFar hFar (hR:=hR) hs a₀
      hU hp hpU hpI hSupp τ hτ hRec
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  obtain ⟨r₁,hr₁,v,Cv,hv,hV,hv₀,hEq,hED⟩ :=
    horizon_actual_graph_gap_lipschitz_germ b w hb hw (hw₀.trans hb₀.symm) hSide
  obtain ⟨r₂,hr₂,B,hB,hwC,hwD,hDiff,hBb,hBw⟩ := horizon_pair_slope_on_small_physical_ball b w hb hw
  obtain ⟨r₃,hr₃,T,hT₀,c,hc,O,hO,hA,hC,hOBox,hBox⟩ :=
    H.actual_horizon_interpolated_graph_joint_box p L b w hb.continuous.continuousAt
      hw.continuousAt hb₀ hw₀ hT
  let r := min 1 (min (r₀/2) (min (r₁/2) (min r₂ r₃)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrOne : r ≤ 1 := min_le_left _ _
  have hr₀' : r < r₀ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hr₁' : r < r₁ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁)))
  have hr₂' : r ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₃' : r ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let K := closedBall (0:SpaceModel) r
  let μ := (volume : Measure SpaceModel).restrict K
  have hS₁ : K ⊆ closedBall 0 r₁ := closedBall_subset_closedBall hr₁'.le
  have hS₂ : K ⊆ closedBall 0 r₂ := closedBall_subset_closedBall hr₂'
  have hS₃ : K ⊆ closedBall 0 r₃ := closedBall_subset_closedBall hr₃'
  have hAC : μ ≪ (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) r₂) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hS₂ le_rfl)
  apply hSep
  apply horizon_actual_physical_graph_contact_on_ball G b w v hv hV hv₀ hr hrOne hB hc
    hb.continuous.continuousOn (hwC.mono hS₂) (hEq.mono hS₁)
    (fun x hx => hED x (closedBall_subset_ball hr₁' hx))
    (fun x hx => ⟨(hBox x (hS₃ hx)).1,(hBox x (hS₃ hx)).2.1⟩)
    (fun x hx t ht => ((hBox x (hS₃ hx)).2.2 t ht).2)
  · intro y hy
    have hMem : y ∈ O := hOBox y.2 (hS₃ hy.2) y.1 hy.1
    exact ⟨fun i j => (hA i j y hMem).contDiffAt (hO.mem_nhds hMem),
      fun i => (hC i y hMem).contDiffAt (hO.mem_nhds hMem)⟩
  · exact fun i => (hwD i).mono hS₂
  · exact fun x hx i => hBw x (hS₂ hx) i
  · exact fun i => ae_iff.mpr (hAC (ae_iff.mp (hBb i)))
  · exact ae_iff.mpr (hAC (ae_iff.mp hDiff))
  · intro x hx
    exact ((hBox x (hS₃ hx)).2.2 (b x) (hBox x (hS₃ hx)).1).1
  · intro ψ hψ hPos hS
    simpa only [horizon_actual_nullAxis_eq_writtenBasis] using
      hSign ψ hψ hPos (hS.trans (closedBall_subset_ball hr₀'))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_recurrent_horizon_not_nullAreaSupport
