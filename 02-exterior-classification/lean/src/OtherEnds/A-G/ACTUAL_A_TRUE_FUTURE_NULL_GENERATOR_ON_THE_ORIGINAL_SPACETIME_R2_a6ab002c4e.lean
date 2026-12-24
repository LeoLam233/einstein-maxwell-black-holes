import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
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

theorem ClassificationInput.the_true_future_null_generator_with_positive_pairing_against_the_actual_inward_section_direction_has_a_strict_future_timelike_difference_after_one_positive_rescaling
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k W:TVec p)
    (null:H.g p k k=0) (future:H.g p k (H.timeDirection p)<0) (inward:0<H.g p k W):
    ∃A:ℝ,0<A ∧ FutureTimelike H.g H.timeDirection p (A • k-W):=by
  let d:=H.g p k W
  let b:=-(H.g p k (H.timeDirection p))
  have dp:0<d:=inward
  have bp:0<b:=neg_pos.mpr future
  let A:=max (max ((H.g p W W)/(2*d)) ((-(H.g p W (H.timeDirection p)))/b)) 0+1
  have bound₁:(H.g p W W)/(2*d)<A:=lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have bound₂:(-(H.g p W (H.timeDirection p)))/b<A:=lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have ab:0<A:=lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have h1: H.g p W W<A*(2*d):=(div_lt_iff₀ (show 0<2*d by positivity)).mp bound₁
  have h2: -(H.g p W (H.timeDirection p))<A*b:=(div_lt_iff₀ bp).mp bound₂
  have sym:H.g p W k=H.g p k W:=by
    obtain ⟨F,hF⟩:=H.lorentz p;rw [hF W k,hF k W];simp only [mul_comm]
  refine ⟨A,ab,?_,?_⟩
  · simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,null,sym]
    dsimp [d] at h1;nlinarith
  · simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    dsimp [b] at h2;nlinarith
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_future_null_generator_with_positive_pairing_against_the_actual_inward_section_direction_has_a_strict_future_timelike_difference_after_one_positive_rescaling
