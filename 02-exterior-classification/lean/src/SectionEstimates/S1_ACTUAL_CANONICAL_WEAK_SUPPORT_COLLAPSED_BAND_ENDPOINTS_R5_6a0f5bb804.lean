import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_HAS_NO_TRUE_LIFTED_BRIDGE_BETWEEN_ORDINARY_BANDS_R6
import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_OLD_SIDE_BANDS_KEEP_ONLY_THE_CORRECT_ORIGINAL_HORIZON

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2500000 in
/-- A bridge starting or ending exactly at a true collapsed
label cannot bypass the turn: staying in either old-side band
for a short interval, it must meet that band's own ordinary
chronology at an interior instant, since no open interval lies
on the true double face. -/
theorem ClassificationInput.actualS1_same_canonical_weak_support_excludes_bridge_at_collapsed_tagged_endpoints
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (Aa : a∈H.cutInExterior) (S0 : ActualS1RetainedOriginalSides H a) :
    let G := actualS1OriginalLabelledWeakSupport H a S0
    let Γ : Set M := OriginalExteriorSideGerm.point '' G
    ∀ {b : ℝ→M} {l : ℝ},ActualS1SameOriginalRoughCausalArc H Γ b l→
      ∀ lifted : ℝ→ActualS1OriginalLabel H,Continuous lifted→
      (∀ t,(lifted t).point=b t) → MapsTo lifted (Icc (0:ℝ) l) G →
      lifted 0∈actualS1OriginalLabelledOldSideBand H a S0.future →
      lifted l∈actualS1OriginalLabelledOldSideBand H a S0.past → False := by
  intro G Γ b l arc lifted lc R LG start finish
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  let U := actualS1OriginalLabelledOldSideBand H a S0.future
  let V := actualS1OriginalLabelledOldSideBand H a S0.past
  have Q0 : ∀ᶠ t in 𝓝 (0:ℝ),lifted t∈U := lc.continuousAt.tendsto.eventually
    ((H.actualS1_actual_labelled_old_side_band_is_open a S0.future S0.future_open).eventually_mem start)
  have Ql : ∀ᶠ t in 𝓝 l,lifted t∈V := lc.continuousAt.tendsto.eventually
    ((H.actualS1_actual_labelled_old_side_band_is_open a S0.past S0.past_open).eventually_mem finish)
  obtain ⟨d,dp,D⟩ := Metric.mem_nhds_iff.mp Q0
  obtain ⟨e,ep,E⟩ := Metric.mem_nhds_iff.mp Ql
  have l0 := arc.1
  let d' := min d (l/3)
  let e' := min e (l/3)
  have d0 : 0<d' := lt_min dp (by linarith only [l0])
  have e0 : 0<e' := lt_min ep (by linarith only [l0])
  have dd : d'≤l/3 := min_le_right _ _
  have ee : e'≤l/3 := min_le_right _ _
  have cl (t : ℝ) : b t∈closure H.outside := by
    rw [←R t]
    exact original_actual_side_germ_base_point_in_exterior_closure H.outside (lifted t)
  have left : ∃ t∈Ioo (0:ℝ) d', b t∈P := by
    by_contra no
    let c := d'/2
    have C : c∈Ioo (0:ℝ) d' := ⟨half_pos d0,half_lt_self d0⟩
    have Ci : c∈Ioo (0:ℝ) l := ⟨C.1,by linarith only [C.2,dd,l0]⟩
    have both : ∀ᶠ t in 𝓝 c,b t∈H.HplusClosed∩H.HminusClosed := by
      filter_upwards [isOpen_Ioo.eventually_mem C] with t T
      have L : t∈Icc (0:ℝ) l := ⟨T.1.le,by linarith only [T.2,dd,l0]⟩
      have dT : t∈ball (0:ℝ) d := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos T.1]
        exact T.2.trans_le (min_le_left _ _)
      have NF := (H.actualS1_old_side_bands_exclude_the_opposite_true_ordinary_chronology
        a S0 (lifted t) (LG L)).1 (D dT)
      have NF' : b t∉F := by rwa [R t] at NF
      exact (H.actualS1_original_chronology_exact_strata_on_exterior_closure (cl t)).2.2.2.mpr
        ⟨fun B=>no ⟨t,T,B⟩,NF'⟩
    exact H.actualS1_one_lifted_original_rough_arc_cannot_dwell_on_double_horizon
      arc Ci lifted lc.continuousAt R both
  have right : ∃ t∈Ioo (l-e') l, b t∈F := by
    by_contra no
    let c := l-e'/2
    have C : c∈Ioo (l-e') l := ⟨by dsimp [c]; linarith only [e0],by dsimp [c]; linarith only [e0]⟩
    have Ci : c∈Ioo (0:ℝ) l := ⟨by linarith only [C.1,ee,l0],C.2⟩
    have both : ∀ᶠ t in 𝓝 c,b t∈H.HplusClosed∩H.HminusClosed := by
      filter_upwards [isOpen_Ioo.eventually_mem C] with t T
      have L : t∈Icc (0:ℝ) l := ⟨by linarith only [T.1,ee,l0],T.2.le⟩
      have eT : t∈ball l e := by
        rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr T.2)]
        have E' : e'≤e := min_le_left _ _
        linarith only [T.1,E']
      have NP := (H.actualS1_old_side_bands_exclude_the_opposite_true_ordinary_chronology
        a S0 (lifted t) (LG L)).2 (E eT)
      have NP' : b t∉P := by rwa [R t] at NP
      exact (H.actualS1_original_chronology_exact_strata_on_exterior_closure (cl t)).2.2.2.mpr
        ⟨NP',fun B=>no ⟨t,T,B⟩⟩
    exact H.actualS1_one_lifted_original_rough_arc_cannot_dwell_on_double_horizon
      arc Ci lifted lc.continuousAt R both
  obtain ⟨s,S,sP⟩ := left
  obtain ⟨t,T,tF⟩ := right
  exact H.actualS1_canonical_weak_support_excludes_a_true_original_bridge_between_open_bands a Aa S0
    arc lifted (fun _ _=>lc.continuousAt) R LG s t
    ⟨S.1,by linarith only [S.2,dd,l0]⟩ ⟨by linarith only [T.1,ee,l0],T.2⟩
    (by linarith only [S.2,T.1,dd,ee,l0]) sP tF

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_canonical_weak_support_excludes_bridge_at_collapsed_tagged_endpoints
