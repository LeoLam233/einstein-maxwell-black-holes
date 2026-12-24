import DOC_STATIONARY_TRUE_SWEEP_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A limit of the actual selected stationary tube whose actual
stationary field is future timelike is still inside the original DOC.
The two approximating endpoints are in the original tube, not
chosen from an enlarged end. -/
theorem ClassificationInput.other_end_actual_future_timelike_tube_limit_is_in_own_DOC
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ closure H.saturatedEnd)
    (hT : FutureTimelike H.g H.timeDirection p (H.T p)) :
    p ∈ H.outside := by
  have hInv (s : ℝ) : MapsTo (H.flow.eval s) H.saturatedEnd H.saturatedEnd := by
    rintro _ ⟨u,q,hq,rfl⟩
    refine ⟨s+u,q,hq,?_⟩
    exact H.flow.add s u q
  have hTube (s : ℝ) : H.flow.eval s p ∈ closure H.saturatedEnd := by
    have ht : ContinuousAt (H.flow.eval s) p := (H.metric_stationary s).1.continuous.continuousAt
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨x,hx,hxe⟩ :=
      mem_closure_iff_nhds.mp hp (H.flow.eval s ⁻¹' U) (ht.tendsto hU)
    exact ⟨H.flow.eval s x,hx,hInv s hxe⟩
  have hLine (s : ℝ) : FutureTimelike H.g H.timeDirection (H.flow.eval s p)
      (H.T (H.flow.eval s p)) := by
    have hdiff : MDifferentiableAt STModel STModel (H.flow.eval s) p := (H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
    have h := H.stationary_futureTimelike s p (H.T p) hT
    rw [stationaryGenerator_pushforward H.flow H.T H.complete_generator s p hdiff] at h
    exact h
  have hMinus := actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
    H.complete_generator p hLine (a:= -1) (b:=0) (by norm_num)
  have hPlus := actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
    H.complete_generator p hLine (a:=0) (b:=1) (by norm_num)
  rw [H.flow.zero] at hMinus hPlus
  have hPastOpen := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  have hFutureOpen := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  obtain ⟨a,ha,hA⟩ := mem_closure_iff_nhds.mp (hTube (-1)) _
    (hPastOpen.mem_nhds hMinus)
  obtain ⟨b,hb,hB⟩ := mem_closure_iff_nhds.mp (hTube 1) _
    (hFutureOpen.mem_nhds hPlus)
  exact ⟨⟨b,hB,hb⟩,⟨a,hA,ha⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_future_timelike_tube_limit_is_in_own_DOC


