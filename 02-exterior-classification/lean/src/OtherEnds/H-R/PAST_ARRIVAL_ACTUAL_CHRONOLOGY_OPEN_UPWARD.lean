import TOD6_OTHER_END_ARRIVAL_ACTUAL_CHRONOLOGY_OPEN_UPWARD
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_past_sphere_arrivals_open_in_time
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (x : H.outside) :
    IsOpen {t : ℝ | ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-t) q.val) x.val} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨q,hq,hC⟩
  have hO := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction x.val
  have hCont : Continuous (fun t : ℝ => H.flow.eval (-t) q.val) :=
    continuous_subtype_val.comp
      ((continuous_snd.comp H.actualOrbitActionMap_continuous).comp (continuous_neg.prodMk continuous_const))
  exact Filter.mem_of_superset (hCont.continuousAt.tendsto (hO.mem_nhds hC))
    (fun s hs => ⟨q,hq,hs⟩)

theorem ClassificationInput.other_end_actual_past_sphere_arrivals_open_in_point
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (t : ℝ) :
    IsOpen {x : H.outside | ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-t) q.val) x.val} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨q,hq,hC⟩
  have hO := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction (H.flow.eval (-t) q.val)
  exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.tendsto (hO.mem_nhds hC))
    (fun y hy => ⟨q,hq,hy⟩)

theorem ClassificationInput.other_end_actual_past_sphere_arrivals_upward
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (x : H.outside)
    (hB : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    {s t : ℝ} (hst : s < t)
    (hs : ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-s) q.val) x.val) :
    ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-t) q.val) x.val := by
  obtain ⟨q,hq,hC⟩ := hs
  exact ⟨q,hq,(actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
    H.complete_generator q.val (H.futureGeneratorOnOriginalTailOrbit (hB q hq)) (neg_lt_neg hst)).trans hC⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_past_sphere_arrivals_open_in_time
#print axioms EMClassification.ClassificationInput.other_end_actual_past_sphere_arrivals_open_in_point
#print axioms EMClassification.ClassificationInput.other_end_actual_past_sphere_arrivals_upward