import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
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

open ClassificationInput
attribute [local instance] actualPathCoverTopology
theorem ClassificationInput.the_true_original_affine_generator_extends_from_its_initial_phase_through_any_overlapping_native_geodesic_chart_whose_physical_phase_matches_once_even_when_the_counterlabelled_time_reverses
    (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel)
    (P:H.OriginalAffineCenteredNativePatch z) (a b:ℝ) (c:ℝ→M×SpaceTimeModel)
    (geo:∀r∈Ioo a b,H.GeoAt c r) (x:ℝ)(px:x∈Ioo P.lo P.hi)(cx:x∈Ioo a b)(matchPhase:P.path x=c x):
    ∃Q:H.OriginalAffineCenteredNativePatch z,Q.lo=min P.lo a ∧ Q.hi=max P.hi b ∧
      EqOn Q.path P.path (Ioo P.lo P.hi) ∧ EqOn Q.path c (Ioo a b) ∧
      Ioo a b⊆H.originalCenteredAffineDomain z:=by
  classical
  let I:=Ioo P.lo P.hi
  let J:=Ioo a b
  have common(r:ℝ)(rp:r∈I)(rc:r∈J):P.path r=c r:=by
    by_cases le:r≤x
    · have pge:∀t∈Icc r x,H.GeoAt P.path t:=fun t h=>P.geo t ⟨rp.1.trans_le h.1,h.2.trans_lt px.2⟩
      have cge:∀t∈Icc r x,H.GeoAt c t:=fun t h=>geo t ⟨rc.1.trans_le h.1,h.2.trans_lt cx.2⟩
      exact ClassificationInput.geo_unique pge cge (right_mem_Icc.mpr le) matchPhase (left_mem_Icc.mpr le)
    · have le':x≤r:=le_of_not_ge le
      have pge:∀t∈Icc x r,H.GeoAt P.path t:=fun t h=>P.geo t ⟨px.1.trans_le h.1,h.2.trans_lt rp.2⟩
      have cge:∀t∈Icc x r,H.GeoAt c t:=fun t h=>geo t ⟨cx.1.trans_le h.1,h.2.trans_lt rc.2⟩
      exact ClassificationInput.geo_unique pge cge (left_mem_Icc.mpr le') matchPhase (right_mem_Icc.mpr le')
  let R:=fun r:ℝ=>if r∈I then P.path r else c r
  have pR:EqOn R P.path I:=fun _ h=>ite_eq_left h
  have cR:EqOn R c J:=by
    intro r rc
    by_cases h:r∈I
    · exact (pR h).trans (common r h rc)
    · exact ite_eq_right h
  have union(r:ℝ)(h:r∈Ioo (min P.lo a) (max P.hi b)):r∈I ∨ r∈J:=by
    rcases (min_lt_iff.mp h.1) with left|right <;> rcases (lt_max_iff.mp h.2) with top|bot
    · exact Or.inl ⟨left,top⟩
    · by_cases e:r<x
      · exact Or.inl ⟨left,e.trans px.2⟩
      · exact Or.inr ⟨cx.1.trans_le (le_of_not_gt e),bot⟩
    · by_cases e:r<x
      · exact Or.inr ⟨right,e.trans cx.2⟩
      · exact Or.inl ⟨px.1.trans_le (le_of_not_gt e),top⟩
    · exact Or.inr ⟨right,bot⟩
  let Q:H.OriginalAffineCenteredNativePatch z:={
    lo:=min P.lo a
    hi:=max P.hi b
    zero:=⟨(min_le_left _ _).trans_lt P.zero.1,P.zero.2.trans_le (le_max_left _ _)⟩
    path:=R
    start:=(pR P.zero).trans P.start
    geo:=by
      intro r hr
      rcases union r hr with hp|hc
      · exact (P.geo r hp).congr (by filter_upwards [isOpen_Ioo.eventually_mem hp] with u hu;exact pR hu)
      · exact (geo r hc).congr (by filter_upwards [isOpen_Ioo.eventually_mem hc] with u hu;exact cR hu) }
  exact ⟨Q,rfl,rfl,pR,cR,fun r hr=>⟨Q,(min_le_right _ _).trans_lt hr.1,hr.2.trans_le (le_max_right _ _)⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_original_affine_generator_extends_from_its_initial_phase_through_any_overlapping_native_geodesic_chart_whose_physical_phase_matches_once_even_when_the_counterlabelled_time_reverses
