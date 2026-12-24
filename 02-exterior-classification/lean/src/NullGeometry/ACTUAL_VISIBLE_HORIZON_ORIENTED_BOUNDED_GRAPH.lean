import TOD6_ACTUAL_ORIENTED_GRAPHBOX
import TOD6_ACTUAL_HORIZON_EXP_ABOVE_END_R2
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The previously constructed physical Lipschitz graph box of the exact
past set is also a one-sided chart of the original D∞ near a visible
future horizon point. Its vertical axis is physically timelike. -/
theorem actual_visible_future_horizon_DOC_oriented_bounded_graph
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let e := extChartAt STModel p
    let z := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∃ b : SpaceModel → ℝ, ∃ K : NNReal, LipschitzWith K b ∧ b 0 = 0 ∧
    (∃ d > 0, ∀ y, b y ∈ Icc (-d) d) ∧
    chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 ∧
      FutureTimelike H.g H.timeDirection p (chartBackward p p (L (eAxis 0))) ∧
    ∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0),
      e.symm (z+L (fluxBoxFrame 1 (by norm_num) u)) ∈ H.outside ↔ u.1 < b u.2 := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  let Q := chronoPast H.g H.timeDirection H.saturatedEnd
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    have hO := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q
    exact Filter.mem_of_superset (hO.mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  have hPast : ∀ {x y : M}, y ∈ Q → Chronological H.g H.timeDirection x y → x ∈ Q := by
    rintro x y ⟨q,hq,hyq⟩ hxy
    exact ⟨q,hq,hxy.trans hyq⟩
  obtain ⟨L,r,hr,d,hd,K,b,hLip,hBnd,hOpen,hpO,hMap,hInj,hRead,hFront,hT⟩ :=
    nullArea_actual_oriented_graphBox H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction hQ hPast hp
  let J := fluxBoxFrame 1 (by norm_num)
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F ∘ J
  let B := Ioo (-d) d ×ˢ ball (0 : SpaceModel) r
  have h0B : (0 : ℝ × SpaceModel) ∈ B := ⟨by change -d < (0:ℝ) ∧ (0:ℝ) < d; exact ⟨neg_lt_zero.mpr hd,hd⟩,by simpa using hr⟩
  have hN : B ∈ 𝓝 (0 : ℝ × SpaceModel) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds h0B
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hpS
  have hX0 : X (0 : ℝ × SpaceModel) = p := by
    change e.symm (z+L (J 0)) = p
    rw [map_zero,map_zero,add_zero,e.left_inv hpS]
  have hb : b 0 = 0 := by
    have h := hFront 0 h0B
    change X 0 ∈ frontier Q ↔ (0:ℝ) = b 0 at h
    rw [hX0] at h
    exact (h.mp hp).symm
  have hFuture : FutureTimelike H.g H.timeDirection p (chartBackward p p (L (eAxis 0))) := by
    have h := hT 0 h0B
    change FutureTimelike H.g H.timeDirection (X 0) (chartBackward p (X 0) (L (eAxis 0))) at h
    rwa [hX0] at h
  have hTime : chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 := by
    rw [chartB_read_at_source H.g p p hpS]
    exact hFuture.1
  have hF0 : (F ∘ J) 0 = z := by
    change z+L (J 0) = z
    rw [map_zero,map_zero,add_zero]
  have hXc : ContinuousAt e.symm ((F ∘ J) 0) := by
    rw [hF0]
    exact (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hzT)
  have hX : ContinuousAt X 0 := hXc.comp ((F.continuous.comp J.continuous).continuousAt)
  have hIopen : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hqy⟩
    have hO' := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q
    exact Filter.mem_of_superset (hO'.mem_nhds hqy) (fun m hm => ⟨q,hq,hm⟩)
  have hXN : ∀ᶠ u in 𝓝 (0 : ℝ × SpaceModel), X u ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd :=
    hX.tendsto.eventually (hIopen.mem_nhds (hX0.symm ▸ hpI))
  refine ⟨L,b,K,hLip,hb,⟨d,hd,hBnd⟩,hTime,hFuture,?_⟩
  filter_upwards [hN,hXN] with u hu hI
  change X u ∈ H.outside ↔ u.1 < b u.2
  change X u ∈ Q ∧ X u ∈ chronoFuture H.g H.timeDirection H.saturatedEnd ↔ _
  exact ⟨fun h => (hRead u hu).mp h.1,fun h => ⟨(hRead u hu).mpr h,hI⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_visible_future_horizon_DOC_oriented_bounded_graph
