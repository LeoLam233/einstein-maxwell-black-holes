import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_SCREEN_FRAME_FIBER_WITH_ITS_OWN_PHYSICAL_BASE_AND_TWO_HONEST_TANGENT_PHASES_IS_A_COMPACT_IMAGE_OF_ALL_WRITTEN_FRAMES_R4
import TOD6_ACTUAL_HORIZON_PHYSICAL_FUTURE_CONORMAL_R2
import GEODESIC_ACTUAL_SPHERE_SCREEN_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem ClassificationInput.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
    (H:ClassificationInput (M:=M) (S:=S)) (q:M) (k l W:TVec q) (a:ℝ) (ha:0<a)
    (hl:l=a • k) (hk:H.g q k k=0) (hf:H.g q k (H.timeDirection q)<0)
    (hw:FutureTimelike H.g H.timeDirection q W)
    (m:OriginalHorizonPhase M×OriginalHorizonPhase M) (hm:m∈H.originalMarkedTwoScreenFiber q k W) :
    LightScreen (H.g q) l m.1.raw.2 m.2.raw.2 ∧ H.g q l l=0 ∧ H.g q l W≠0 ∧ H.g q l (H.timeDirection q)<0 := by
  obtain ⟨_,_,_,_,hX,hY,hXX,hYY,hXY⟩:=hm
  have hL (v:TVec q): H.g q l v=a*H.g q k v := calc
    _=H.g q v l:=(actualMetric_symmetry H.g H.lorentz q) _ _
    _=H.g q v (a • k):=congrArg (H.g q v) hl
    _=a*H.g q v k:=(H.g q v).map_smul a k
    _=a*H.g q k v:=congrArg (fun t:ℝ => a*t) ((actualMetric_symmetry H.g H.lorentz q) _ _)
  have hN:H.g q k l=0:=calc
    _=H.g q k (a • k):=congrArg (H.g q k) hl
    _=a*H.g q k k:=(H.g q k).map_smul _ _
    _=0:=(congrArg (fun t:ℝ => a*t) hk).trans (mul_zero _)
  have hN':H.g q l l=0:=(hL l).trans ((congrArg (fun t:ℝ => a*t) hN).trans (mul_zero _))
  have hF':H.g q l (H.timeDirection q)<0:=(hL _).trans_lt (mul_neg_of_pos_of_neg ha hf)
  have hPair:=actualFutureCausal_pair_timelike_negative H.g H.lorentz H.timeDirection q
    (H.timelike_direction _) (show FutureCausal H.g H.timeDirection q l from ⟨hN'.le,hF'⟩) hw
  exact ⟨⟨(hL _).trans ((congrArg (fun t:ℝ => a*t) hX).trans (mul_zero _)),
    (hL _).trans ((congrArg (fun t:ℝ => a*t) hY).trans (mul_zero _)),hXX,hYY,hXY⟩,hN',hPair.ne,hF'⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_positive_original_null_scale_and_both_marked_fiber_vectors_pay_real_screen_and_observer_slots
