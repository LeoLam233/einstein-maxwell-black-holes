import DOC_STATIONARY_CLOCK_R2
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

theorem ClassificationInput.the_true_exponential_collar_from_a_compact_zero_clock_level_has_one_radius_for_the_whole_stationary_sheet_and_reproduces_the_same_spacetime_fields_and_original_Killing_generator_at_every_radius
    {Y:Type*} [TopologicalSpace Y] [CompactSpace Y] (H:ClassificationInput (M:=M) (S:=S))
    (P:StationaryFlow Y) (Z:ℝ→Y→M) (O:Set (ℝ×Y)) (oo:IsOpen O)
    (atZero:∀y:Y,((0:ℝ),y)∈O):
    let E:=fun r u:ℝ=>fun y:Y=>H.flow.eval u (Z r (P.eval (-u) y))
    ∃ε:ℝ,0<ε ∧ ∀r:ℝ,|r|<ε→∀u:ℝ,∀y:Y,
      (r,P.eval (-u) y)∈O ∧
      (∀t:ℝ,E r (u+t) (P.eval t y)=H.flow.eval t (E r u y)) ∧
      velocity (fun t:ℝ=>E r (u+t) (P.eval t y)) 0=H.T (E r u y) ∧
      ∀t:ℝ,∀v w:TVec (E r u y),
        let L:=mfderiv STModel STModel (H.flow.eval t) (E r u y)
        H.g (E r (u+t) (P.eval t y)) (L v) (L w)=H.g (E r u y) v w ∧
        H.F (E r (u+t) (P.eval t y)) (L v) (L w)=H.F (E r u y) v w:=by
  intro E
  have rect:({0}:Set ℝ) ×ˢ (univ:Set Y)⊆O:=by
    rintro ⟨r,y⟩ ⟨hr,_⟩
    have eq:r=0:=hr
    simpa only [eq] using atZero y
  obtain ⟨U,V,uo,_,has,all,inside⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ oo rect
  obtain ⟨ε,pos,ball⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (has (mem_singleton (0:ℝ))))
  refine ⟨ε,pos,?_⟩
  intro r hr u y
  have iu:r∈U:=ball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr)
  have shift(t:ℝ):E r (u+t) (P.eval t y)=H.flow.eval t (E r u y):=by
    have neg:P.eval (-(u+t)) (P.eval t y)=P.eval (-u) y:=by rw [←P.add,show -(u+t)+t= -u by ring]
    change H.flow.eval (u+t) (Z r (P.eval (-(u+t)) (P.eval t y)))=H.flow.eval t (H.flow.eval u (Z r (P.eval (-u) y)))
    rw [neg,add_comm u t,H.flow.add]
  refine ⟨inside ⟨iu,all (mem_univ _)⟩,shift,?_,?_⟩
  · have eq:(fun t:ℝ=>E r (u+t) (P.eval t y))=(fun t:ℝ=>H.flow.eval t (E r u y)):=funext shift
    rw [eq,(H.complete_generator (E r u y)).2,H.flow.zero]
  · intro t v w L
    rw [shift]
    exact ⟨((H.metric_stationary t).2 (E r u y) v w).symm,((H.field_stationary t).2 (E r u y) v w).symm⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_exponential_collar_from_a_compact_zero_clock_level_has_one_radius_for_the_whole_stationary_sheet_and_reproduces_the_same_spacetime_fields_and_original_Killing_generator_at_every_radius
