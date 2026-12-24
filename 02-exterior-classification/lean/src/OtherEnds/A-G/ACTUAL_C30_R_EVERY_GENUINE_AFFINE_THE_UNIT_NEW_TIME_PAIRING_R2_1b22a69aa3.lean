import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
import TOD6_OTHER_END_ACTUAL_THE_CANONICAL_TRANSVERSE_ON_THE_ACTUAL_POSITIVE_BUT_NONORTHOGONAL_SCREEN_PLANE_IS_UNIQUE_AND_INDEPENDENT_OF_THE_AUXILIARY_OBSERVER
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

theorem ClassificationInput.the_true_level_of_the_whole_horizon_clock_has_two_tilted_screen_columns_with_their_original_positive_gram_and_the_unique_transverse_null_with_pairing_one_against_its_actual_positive_time_derivative
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k X Y:TVec p)
    (hk:H.g p k k=0) (hx:H.g p k X=0) (hy:H.g p k Y=0)
    (future:H.g p k (H.timeDirection p)<0) (gram:0<horizonScreenGramDet (H.g p) X Y)
    (c a b:ℝ) (cp:0<c):
    let K:=c • k
    let A:=X+a • k
    let B:=Y+b • k
    let N:=H.originalHorizonPhysicalTransverse p K A B (H.timeDirection p)
    horizonScreenGramDet (H.g p) A B=horizonScreenGramDet (H.g p) X Y ∧
      H.g p K N=1 ∧ H.g p A N=0 ∧ H.g p B N=0 ∧ H.g p N N=0 ∧
        0<H.g p N (H.timeDirection p) ∧
          ∀n:TVec p,H.g p K n=1→H.g p A n=0→H.g p B n=0→H.g p n n=0→n=N:=by
  intro K A B N
  have symm:=actualMetric_symmetry H.g H.lorentz p
  have tilt(U V:TVec p)(u v:ℝ)(hu:H.g p k U=0)(hv:H.g p k V=0):
      H.g p (U+u • k) (V+v • k)=H.g p U V:=by
    have rev:H.g p U k=0:=(symm U k).trans hu
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    rw [rev,hv,hk];ring
  have det:horizonScreenGramDet (H.g p) A B=horizonScreenGramDet (H.g p) X Y:=by
    change H.g p A A*H.g p B B-(H.g p A B)^2=_
    rw [tilt X X a a hx hx,tilt Y Y b b hy hy,tilt X Y a b hx hy]
    rfl
  have nul:H.g p K K=0:=by simp [K,hk]
  have ax:H.g p K A=0:=by simp [K,A,hx,hk]
  have ay:H.g p K B=0:=by simp [K,B,hy,hk]
  have time:H.g p K (H.timeDirection p)<0:=by
    change H.g p (c • k) (H.timeDirection p)<0
    simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg cp future
  have good:horizonScreenGramDet (H.g p) A B≠0:=by rw [det];exact gram.ne'
  have slots:=H.original_horizon_physical_transverse_slots p K A B (H.timeDirection p) nul ax ay time.ne good time
  have unique:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely (H.g p) K A B (H.timeDirection p) symm nul ax ay time.ne good
  exact ⟨det,slots.1,slots.2.1,slots.2.2.1,slots.2.2.2.1,slots.2.2.2.2,unique.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_level_of_the_whole_horizon_clock_has_two_tilted_screen_columns_with_their_original_positive_gram_and_the_unique_transverse_null_with_pairing_one_against_its_actual_positive_time_derivative
