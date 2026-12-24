import TOD6_OTHER_END_ACTUAL_CORNER_REAL_CONTINUED_HEIGHTS_SIGNED_NULL_DUALS_R2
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

theorem the_original_two_null_normals_with_the_same_vertical_normalization_and_a_spacelike_common_lip_have_strictly_opposite_transverse_derivatives_of_the_same_height_gap
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B:E→L[ℝ]E→L[ℝ]ℝ) (N P:E→L[ℝ]ℝ) (W k l:E) (sym:∀v w,B v w=B w v)
    (cross:∀v,B W v=0→0≤B v v)
    (unitN:N W=1) (unitP:P W=1) (lo:∀v,N v= -B k v) (up:∀v,P v= -B l v)
    (kn:k≠0) (ks:B k k=0) (ls:B l l=0)
    (lip:∀v:E,v≠0→N v=0→P v=0→0<B v v):
    B k l<0 ∧ 0<(N-P) l ∧ (N-P) k<0:=by
  have kw:B k W= -1:=by linarith only [lo W,unitN]
  have lw:B l W= -1:=by linarith only [up W,unitP]
  have sd:B l k=B k l:=sym _ _
  have ort:B W (k-l)=0:=by rw [map_sub,sym W k,sym W l,kw,lw,sub_self]
  have ps:=cross (k-l) ort
  simp only [map_sub,sub_apply,ks,ls,sd] at ps
  have nonpos:B k l≤0:=by linarith only [ps]
  have cut:B k l≠0:=by
    intro zero
    have hn:N k=0:=by rw [lo k,ks,neg_zero]
    have hp:P k=0:=by rw [up k,sd,zero,neg_zero]
    exact (lt_irrefl 0) ((lip k kn hn hp).trans_le ks.le)
  have neg:B k l<0:=lt_of_le_of_ne nonpos cut
  refine ⟨neg,?_,?_⟩
  · change 0<N l-P l
    rw [lo,up,ls,neg_zero,sub_zero];exact neg_pos.mpr neg
  · change N k-P k<0
    rw [lo,up,ks,neg_zero,sd];linarith only [neg]
end
end EMClassification
#print axioms EMClassification.the_original_two_null_normals_with_the_same_vertical_normalization_and_a_spacelike_common_lip_have_strictly_opposite_transverse_derivatives_of_the_same_height_gap
