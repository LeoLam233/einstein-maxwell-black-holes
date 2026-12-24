import TOD6_OTHER_END_ACTUAL_A_GENUINE_COMPACT_FAMILY_OF_DISPLACED_ORDINARY_SCREEN_CENTERS_WITH_ITS_PHYSICAL_POSITIVE_LONGITUDINAL_CLOCK_AND_CANONICAL_PAST_NULL_HAS_THE_TRUE_DOC_ON_EXACTLY_THE_POSITIVE_HEIGHT_SIDE_R3
import TOD6_OTHER_END_ACTUAL_ON_ONE_AND_THE_SAME_ORIGINAL_ORDINARY_COMPACT_UNIT_FLOW_THE_COMPLETE_TRUE_TUBE_HAS_POSITIVE_CLOCK_CANONICAL_NULL_TRANSVERSE_AND_EXACT_UNIT_SCREEN_PAIRINGS_AT_EVERY_REAL_TIME_R4
import TOD6_OTHER_END_ACTUAL_THE_ROUGH_COMPACT_MARKED_FAMILY_HAS_ONE_FULL_SCREEN_DISK_ON_WHICH_ITS_ACTUAL_MOVING_BASE_AND_ITS_CANONICAL_SECOND_EXPONENTIAL_NULL_ARE_A_CONTINUOUS_PHYSICAL_TANGENT_PHASE_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6900
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsOriginalDOCAtPositiveTubeHeights
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
  ∃ δ>0,∃ η>0,∀ z:P,∀ a:ℝ×ℝ,‖a‖≤δ → ∀ r:ℝ,|r|<η → (H.originalMarkedOrbitTube (γ z) L W (E z) (r,(a,0))∈H.outside ↔ 0<r)

theorem ClassificationInput.other_end_actual_the_original_positive_radical_clock_and_the_same_continuous_transverse_native_phase_pay_a_true_DOC_half_tube_on_one_full_compact_screen_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hH:∃ τ>0,∀ a:ℝ×ℝ,‖a‖<τ → ∀ z:P,∀ t:ℝ,
      let q:=H.originalMarkedOrbitDisk (γ z) (E z) a t
      q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hα:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):
    H.OwnsOriginalDOCAtPositiveTubeHeights γ L W E:=by
  let F:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitDisk (γ z) (E z) a
  let K:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitRadial (γ z) L (E z) (a,0)
  let n:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,0)
  let Φ:=fun q:(ℝ×ℝ)×P => (⟨(F q.1 q.2 0,n q.1 q.2)⟩:OriginalHorizonPhase M)
  obtain ⟨τ,hτ,hO⟩:=hH
  obtain ⟨d,hd,hD⟩:=hα
  obtain ⟨e,he,hE⟩:=hN
  obtain ⟨c,hc,hC⟩:=H.other_end_actual_true_displaced_disk_base_and_same_canonical_second_stage_null_have_joint_physical_phase_continuity_on_a_uniform_disk
    γ hb L W E hW hPair hSc hSt
  let ε:=min (min τ d) (min e c)
  have hε:0<ε:=lt_min (lt_min hτ hd) (lt_min he hc)
  let R:=ε/2
  have hR:0<R:=half_pos hε
  have hRD:R<ε:=half_lt_self hε
  let B:=Metric.closedBall (0:ℝ×ℝ) R
  let _ : CompactSpace B:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A:=fun x:B×P => ((x.1.val,x.2):((ℝ×ℝ)×P))
  let A₁:=fun x:B×P => x.1.val
  let A₂:=fun x:B×P => x.2
  have hA:Continuous A:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hU(x:B×P):‖x.1.val‖<ε:=(show ‖x.1.val‖≤R from by simpa only [B,mem_closedBall,dist_zero_right] using x.1.property).trans_lt hRD
  have hO'(x:B×P)(t:ℝ):F (A₁ x) (A₂ x) t∈H.HplusClosed ∧ F (A₁ x) (A₂ x) t∈chronoFuture H.g H.timeDirection H.saturatedEnd:=
    hO _ ((hU x).trans_le ((min_le_left _ _).trans (min_le_left _ _))) _ t
  have hΦ:Continuous (Φ ∘ A):=continuous_iff_continuousAt.mpr (fun x =>
    (hC (A₁ x) ((hU x).trans_le ((min_le_right _ _).trans (min_le_right _ _))) (A₂ x)).comp (f:=A) hA.continuousAt)
  let b:=fun x:B×P => F (A₁ x) (A₂ x) 0
  let k:=fun x:B×P => K (A₁ x) (A₂ x)
  let N:=fun x:B×P => n (A₁ x) (A₂ x)
  have hB:Continuous b:=(original_horizon_phase_base_continuous (M:=M)).comp (f:=Φ ∘ A) hΦ
  have hNread(x:B×P):ContinuousAt (fun y:B×P => chartForward (b x) (b y) (N y)) x:=
    ((H.original_horizon_phase_chart_read_continuousAt (b x) (Φ (A x)) (mem_extChartAt_source _)).comp (f:=Φ ∘ A) hΦ.continuousAt).snd
  have hData(x:B×P):H.g (b x) (k x) (k x)=0 ∧ H.g (b x) (k x) (H.timeDirection (b x))<0 ∧
      H.g (b x) (N x) (N x)=0 ∧ H.g (b x) (k x) (N x)=1:=by
    obtain ⟨hk,hF,_,hMix,_,_,hnn,_⟩:=hE (A₁ x) ((hU x).trans_le ((min_le_right _ _).trans (min_le_left _ _))) (A₂ x) 0
    exact ⟨hk,hF,hnn,hMix⟩
  have hCurve(x:B×P):F (A₁ x) (A₂ x) 0=b x ∧ ContinuousAt (F (A₁ x) (A₂ x)) 0 ∧
      (∀ᶠ t:ℝ in 𝓝 0,F (A₁ x) (A₂ x) t∈H.HplusClosed) ∧ ∃ v:ℝ,0<v ∧ MDifferentiableAt RModel STModel (F (A₁ x) (A₂ x)) 0 ∧
        (show SpaceTimeModel from mfderiv RModel STModel (F (A₁ x) (A₂ x)) 0 (1:ℝ))=v • k x:=by
    obtain ⟨hDiff,_,hLo,_,hVel⟩:=hD (A₁ x) ((hU x).trans_le ((min_le_left _ _).trans (min_le_right _ _))) (A₂ x) 0
    exact ⟨rfl,hDiff.continuousAt,Eventually.of_forall (fun t => (hO' x t).1),_,lt_trans (by norm_num : (0:ℝ)<1/2) hLo,hDiff,hVel⟩
  obtain ⟨η,hη,hSide⟩:=H.other_end_actual_compact_family_of_displaced_screen_centers_with_an_actual_positive_radical_clock_pays_the_true_DOC_half_tube_without_renormalizing_the_transverse
    b hB (fun x => hO' x 0) k N hNread (fun x => (hData x).1) (fun x => (hData x).2.1)
    (fun x => (hData x).2.2.1) (fun x => (hData x).2.2.2) (fun x => F (A₁ x) (A₂ x)) hCurve
  refine ⟨R,hR,η,hη,?_⟩
  intro z a ha r hr
  let u:B:=⟨a,by simpa only [B,mem_closedBall,dist_zero_right] using ha⟩
  exact hSide (u,z) r hr

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_original_positive_radical_clock_and_the_same_continuous_transverse_native_phase_pay_a_true_DOC_half_tube_on_one_full_compact_screen_disk
