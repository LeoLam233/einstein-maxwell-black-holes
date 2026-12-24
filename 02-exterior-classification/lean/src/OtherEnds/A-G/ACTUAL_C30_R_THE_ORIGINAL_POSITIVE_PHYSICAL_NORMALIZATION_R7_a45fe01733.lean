import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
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

theorem ClassificationInput.the_true_positive_pair_of_original_null_columns_normalizes_the_second_one_by_its_physical_metric_and_forces_the_reciprocal_scale_at_its_stationary_translate
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(p:M)(k l:TVec p)(K L:TVec (H.flow.eval s p))
    (a b:ℝ)(pa:0<a)(_pb:0<b)(src:0<H.g p k l)(tgt:0<H.g (H.flow.eval s p) K L)
    (pk:H.framePush s p k=a • K)(pl:H.framePush s p l=b • L):
    let r:=(2*H.g p k l)⁻¹;let R:=(2*H.g (H.flow.eval s p) K L)⁻¹
    0<r ∧ 0<R ∧ H.g p k (r • l)=1/2 ∧ H.g (H.flow.eval s p) K (R • L)=1/2 ∧
      H.framePush s p (r • l)=a⁻¹ • (R • L):=by
  intro r R
  let v:=H.g p k l;let V:=H.g (H.flow.eval s p) K L
  have v0:0<v:=src
  have V0:0<V:=tgt
  have e:H.g (H.flow.eval s p) (H.framePush s p k) (H.framePush s p l)=H.g p k l:=H.framePush_pair s p k l
  rw [pk,pl] at e
  let G:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (H.flow.eval s p)
  have mul:G (a • K) (b • L)=a*(b*V):=calc
    G (a • K) (b • L)=(a • G K) (b • L):=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f (b • L)) (G.map_smul a K)
    _=a*(G K (b • L)):=rfl
    _=a*(b*V):=congrArg (fun c:ℝ=>a*c) ((G K).map_smul b L)
  have eq:a*(b*V)=v:=mul.symm.trans e
  have scal:r*b=a⁻¹*R:=by
    change (2*v)⁻¹*b=a⁻¹*(2*V)⁻¹
    field_simp [ne_of_gt v0,ne_of_gt V0,ne_of_gt pa]
    nlinarith [eq]
  refine ⟨inv_pos.mpr (mul_pos (by norm_num) v0),inv_pos.mpr (mul_pos (by norm_num) V0),?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul]
    change (2*v)⁻¹*v=1/2
    field_simp [ne_of_gt v0]
  · rw [map_smul,smul_eq_mul]
    change (2*V)⁻¹*V=1/2
    field_simp [ne_of_gt V0]
  · let J:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush s p
    let ll:SpaceTimeModel:=l
    let vv:SpaceTimeModel:=L
    have atL:J ll=b • vv:=pl
    have step:J (r • ll)=r • J ll:=J.map_smul r ll
    change J (r • ll)=a⁻¹ • (R • vv)
    rw [step,atL,smul_smul r b vv,smul_smul a⁻¹ R vv,scal]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_positive_pair_of_original_null_columns_normalizes_the_second_one_by_its_physical_metric_and_forces_the_reciprocal_scale_at_its_stationary_translate
