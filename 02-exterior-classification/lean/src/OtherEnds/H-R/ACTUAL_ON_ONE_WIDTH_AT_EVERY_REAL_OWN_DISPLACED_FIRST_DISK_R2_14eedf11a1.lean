import TOD6_OTHER_END_ACTUAL_ALL_RADIAL_CROSS_SLOTS_OF_ONE_GENUINE_COMPACT_MARKED_TUBE_EQUAL_THEIR_OWN_FIRST_DISK_VALUES_AT_EVERY_SIGNED_HEIGHT_ON_ONE_UNIFORM_OPEN_DISK_R2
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

def ClassificationInput.OwnsAllTimeRadialCrossConstancy
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ z:P,∀ s:ℝ,∀ v:OriginalGeneratorTubeParameters,
    let F:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    H.originalIntrinsicTwoSlot F (w.1,(w.2,s)) v n=H.originalIntrinsicTwoSlot F (0,(w.2,s)) v n

theorem ClassificationInput.other_end_actual_all_original_times_share_the_identical_signed_normal_cross_pairings_of_their_very_own_displaced_first_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hConst:H.OwnsActualMarkedRadialCrossConstancy γ L W E):
    H.OwnsAllTimeRadialCrossConstancy γ L W E:=by
  obtain ⟨R,hR',hC⟩:=hConst
  obtain ⟨d,hd,hIdent⟩:=H.other_end_actual_all_intrinsic_metric_pairs_of_the_physical_tube_at_every_real_time_equal_the_exact_same_restarted_mark_on_one_width γ hγ L W E σ hR hDyn hA
  refine ⟨min R d,lt_min hR' hd,?_⟩
  intro w hw z s v
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  have hg:=hC w (hw.trans_le (min_le_left _ _)) (σ z s) v
  have hA':‖w.2‖≤‖w‖:=by simpa only [Prod.norm_def] using (le_max_right ‖w.1‖ ‖w.2‖)
  have hO:‖((0:ℝ),w.2)‖<d:=by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact hA'.trans_lt (hw.trans_le (min_le_right _ _))
  exact (hIdent z s w (hw.trans_le (min_le_right _ _)) v n).trans (hg.trans (hIdent z s (0,w.2) hO v n).symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_original_times_share_the_identical_signed_normal_cross_pairings_of_their_very_own_displaced_first_disk
