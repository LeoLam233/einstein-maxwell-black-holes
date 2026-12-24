import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_STRATA_AND_SELECTED_EPIGRAPH
import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_GERM_TOPOLOGY_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M]

/-- Containing the actual chosen open side in a genuine retained
filter forces its actual base event into the closure of that side.
The projection does not choose or identify another side. -/
theorem OriginalExteriorSideGerm.point_in_closure_of_set_in_retained_germ
    {S : M→Set (Set M)} (l : OriginalExteriorSideGerm S) {A : Set M} (T : A∈l.germ) :
    l.point∈closure A := by
  obtain ⟨V,_V,_C,E⟩ := l.actual
  have : NeBot l.germ := l.germ_neBot
  have R : l.germ≤𝓝 l.point := by
    rw [E]
    exact nhdsWithin_le_nhds
  exact mem_closure_of_tendsto (show Tendsto id l.germ (𝓝 l.point) from by rwa [Tendsto,map_id]) T

variable {S : Type*} [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- A continuous lift of an actual rough arc to the original
separated closure keeps one genuine chosen epigraph near the
double-face point. Identical ambient projections of another
label do not entitle that label to enter this conclusion. -/
theorem ClassificationInput.actualS1_lifted_original_arc_keeps_one_actual_selected_closed_branch_at_turn
    (H : ClassificationInput (M:=M) (S:=S)) (b : ℝ→M)
    (lifted : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (t : ℝ)
    (liftC : ContinuousAt lifted t)
    (read : ∀ s,(lifted s).point=b s)
    (hp : b t∈H.HplusClosed) (hm : b t∈H.HminusClosed) :
    let p := b t
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ side : Set M,IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
        (lifted t).germ=𝓝[side] p ∧
        (∀ᶠ q in 𝓝 p,q∈side↔
          D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
            (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
        ∀ᶠ s in 𝓝 t,b s∈closure side := by
  rw [←read t] at hp hm ⊢
  obtain ⟨D,F,side,O,C,sub,E,stay⟩ :=
    H.actualS1_selected_original_label_keeps_native_epigraph_side (lifted t) hp hm
  have own : side∈(lifted t).germ := by rw [E]; exact self_mem_nhdsWithin
  have V : IsOpen (OriginalExteriorSideGerm.germOpen side : Set
      (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) :=
    OriginalExteriorSideGerm.isOpen_germ side O
  have n : ∀ᶠ s in 𝓝 t,side∈(lifted s).germ := liftC.tendsto.eventually (V.mem_nhds own)
  refine ⟨D,F,side,O,C,sub,E,stay,n.mono (fun s S=>?_)⟩
  rw [←read s]
  exact (lifted s).point_in_closure_of_set_in_retained_germ S

end
end EMClassification
#print axioms EMClassification.OriginalExteriorSideGerm.point_in_closure_of_set_in_retained_germ
#print axioms EMClassification.ClassificationInput.actualS1_lifted_original_arc_keeps_one_actual_selected_closed_branch_at_turn

