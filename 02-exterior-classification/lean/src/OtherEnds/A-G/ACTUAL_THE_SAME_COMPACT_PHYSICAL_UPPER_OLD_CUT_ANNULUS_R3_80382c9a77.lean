import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_TRANSVERSE_NULLS_OVER_COMPACT_TRUE_LAMBDA_FRAMES_HAVE_ONE_RETURN_FREE_RADIUS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_TUBE_ANNULUS_EXCLUSION
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Whole annular exclusion in the real lifted old cut follows from
central physical transverse-null phases over Λ. In particular the
central nonreturn premise previously needed by the abstract tube
lemma has been paid from the acausal cut and its actual base point. -/
theorem ClassificationInput.other_end_actual_same_compact_old_Lambda_frames_exclude_the_true_tube_upper_annulus
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (L : X→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (hL : Continuous L)
    (hΛ : ∀ x, L x∈closure (H.otherEndActualSeparatedOriginalCut x₀.val) \ H.otherEndActualSeparatedOriginalCut x₀.val)
    (k N : (x : X)→TVec (L x).point)
    (hChart : ∀ x, ContinuousAt (fun y => ((extChartAt STModel (L x).point) (L y).point,
      chartForward (L x).point (L y).point (N y))) x)
    (hk : ∀ x, H.g (L x).point (k x) (k x)=0) (hF : ∀ x, H.g (L x).point (k x) (H.timeDirection (L x).point)<0)
    (hn : ∀ x, H.g (L x).point (N x) (N x)=0) (hp : ∀ x, H.g (L x).point (k x) (N x)=1) :
    ∃ R>0, ∀ rr∈Ioc (0:ℝ) R, ∀ Ψ : E × (X × Icc (rr/2) rr)→M,
      (∀ p : X × Icc (rr/2) rr, ContinuousAt Ψ (0,p)) →
      (∀ p : X × Icc (rr/2) rr, Ψ (0,p)∈H.outside) →
      (∀ p : X × Icc (rr/2) rr, Ψ (0,p)=H.actualExpBase ((L p.1).point,p.2.val • N p.1)) →
      ∃ δ>0, ∀ b : E, ‖b‖<δ → ∀ p : X × Icc (rr/2) rr,
        Ψ (b,p)∈H.outside ∧ Ψ (b,p)∉Subtype.val '' H.actualExteriorSectionComponent x₀ := by
  obtain ⟨R,hR,hNo⟩ := H.other_end_actual_true_transverse_nulls_over_a_compact_original_Lambda_family_share_a_forbidden_radius
    x₀.val x₀.property L hL hΛ k N hChart hk hF hn hp
  refine ⟨R,hR,?_⟩
  intro rr hrr Ψ hC hIn hId
  apply H.original_compact_tube_annulus_exclusion x₀ rr Ψ hC hIn
  intro p hM
  obtain ⟨u,⟨v,_,hv⟩,hu⟩ := hM
  have hCut : Ψ (0,p)∈range H.cut.inclusion := by
    rw [←hu,←hv]
    exact v.property
  have hP := hNo p.1 p.2.val ⟨(half_pos hrr.1).trans_le p.2.property.1,p.2.property.2.trans hrr.2⟩
  rw [←hId p] at hP
  exact hP ⟨hCut,hIn p⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_compact_old_Lambda_frames_exclude_the_true_tube_upper_annulus
