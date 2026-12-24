import RAY_ACTUAL_SHORTER_RELATIONS_R3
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
theorem ClassificationInput.the_actual_physical_geodesic_on_a_signed_open_interval_pays_its_own_positive_affine_time_change_through_any_preassigned_original_event
    (H:ClassificationInput (M:=M) (S:=S)) (c:ℝ→M×SpaceTimeModel)
    (a b s t d:ℝ) (dp:0<d) (geo:∀w∈Ioo a b,H.GeoAt c w):
    let A:=(a-s)/d+t; let B:=(b-s)/d+t
    let C:=fun w:ℝ=>phaseScale d (c (d*(w-t)+s))
    (∀u:ℝ,u∈Ioo a b ↔ (u-s)/d+t∈Ioo A B) ∧ C t=phaseScale d (c s) ∧
      (∀u:ℝ,C ((u-s)/d+t)=phaseScale d (c u)) ∧ ∀w∈Ioo A B,H.GeoAt C w:=by
  intro A B C
  have dn:d≠0:=dp.ne'
  have exactAt(u:ℝ):C ((u-s)/d+t)=phaseScale d (c u):=by
    change phaseScale d (c (d*(((u-s)/d+t)-t)+s))=phaseScale d (c u)
    rw [show d*(((u-s)/d+t)-t)+s=u by field_simp;ring]
  have ord(u:ℝ):u∈Ioo a b ↔ (u-s)/d+t∈Ioo A B:=by
    change a<u∧u<b ↔ (a-s)/d+t<(u-s)/d+t ∧ (u-s)/d+t<(b-s)/d+t
    simp only [add_lt_add_iff_right,div_lt_div_iff_of_pos_right dp,sub_lt_sub_iff_right]
  refine ⟨ord,?_,exactAt,?_⟩
  · change phaseScale d (c (d*(t-t)+s))=_;rw [sub_self,mul_zero,zero_add]
  intro w hw
  have idw:((d*(w-t)+s)-s)/d+t=w:=by field_simp;ring
  have prem:d*(w-t)+s∈Ioo a b:=(ord _).mpr (idw.symm ▸ hw)
  have old:=geo _ prem
  let shifted:=fun u:ℝ=>c (u+s)
  have take:H.GeoAt shifted (d*(w-t)):=old.shift
  let stretched:=fun u:ℝ=>phaseScale d (shifted (d*u))
  have law:H.GeoAt stretched (w-t):=take.affine_scale
  have v:H.GeoAt (fun u:ℝ=>stretched (u+(-t))) w:=(show H.GeoAt stretched (w+(-t)) by simpa only [sub_eq_add_neg] using law).shift
  simpa only [C,stretched,shifted,sub_eq_add_neg] using v
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_physical_geodesic_on_a_signed_open_interval_pays_its_own_positive_affine_time_change_through_any_preassigned_original_event
