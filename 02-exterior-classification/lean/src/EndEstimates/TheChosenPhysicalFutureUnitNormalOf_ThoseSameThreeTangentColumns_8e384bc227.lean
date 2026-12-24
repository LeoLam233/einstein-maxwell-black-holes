import C30RTod6UniformOriginalFiniteFluxAtlas
import integration_tod3.SpinActualTheTrueFiniteFaceNormalComesFromTheSameHorizontalRankGramAndARegularTimelikeAxisWithoutTheKillingClock
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinEnd Tod3.SpinClifford
open scoped ContDiff Topology Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- In the ambient four-dimensional space, three truly positive Gram columns
and one orthogonal unit timelike normal already span every direction.
There is no additional spanning assumption to pay at an omitted axis. -/
theorem c30rTod6_three_genuinely_spacelike_columns_and_their_actual_unit_normal_span_the_whole_physical_tangent_space
 (B:ChartBilinear)(V:Ix3→E)(n:E)
 (pos:∀b:Tangent,b≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) b)
 (orth:∀i,B n (V i)=0)(unit:B n n= -1):
 ∀v:E,∃c:ℝ,∃b:Tangent,v=c • n+∑i:Ix3,b i • V i:=by
 classical
 let U:Tangent→E:=fun b=>∑i:Ix3,b i • V i
 have sq(b:Tangent):B (U b) (U b)=spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) b:=by
  unfold spinPhysicalQuadratic
  simp only [U,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change b j*(b i*B (V i) (V j))=B (V i) (V j)*b i*b j
  ring
 have zero(b:Tangent)(hz:U b=0):b=0:=by
  by_contra ne
  apply (pos b ne).ne'
  rw [←sq,hz] <;> simp
 have ort(b:Tangent):B n (U b)=0:=by
  simp only [U,map_sum,map_smul,orth,smul_zero,Finset.sum_const_zero]
 let L:E→L[ℝ]E:=(axisRead 0).smulRight n+∑i:Ix3,(axisRead i.succ).smulRight (V i)
 have lr(z:E):L z=z 0 • n+U (fun i=>z i.succ):=by
  simp only [L,U,_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.smulRight_apply] <;> rfl
 have inj0(z:E)(hz:L z=0):z=0:=by
  let b:Tangent:=fun i=>z i.succ
  have eq:z 0 • n+U b=0:=(lr z).symm.trans hz
  have atn:=congrArg (B n) eq
  change B n (z 0 • n+U b)=B n 0 at atn
  rw [map_add,map_smul,unit,ort,map_zero,smul_eq_mul] at atn
  have z0:z 0=0:=by linarith only [atn]
  have bz:b=0:=zero b (by simpa only [z0,zero_smul,zero_add] using eq)
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun i=>?_) k
  · exact z0
  · exact congrFun bz i
 have inj:Injective L:=by
  intro x y eq
  exact sub_eq_zero.mp (inj0 (x-y) (by rw [map_sub,eq,sub_self]))
 have onto:Surjective L:=(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj
 intro v
 obtain ⟨z,w⟩:=onto v
 exact ⟨z 0,fun i=>z i.succ,w.symm.trans (lr z)⟩

/-- Uniqueness for the future unit normal selected by the original spacetime.
Both candidates use the same actual three-plane. The observer only fixes the
sign, and need not be the Killing field or belong to the chart. -/
theorem c30rTod6_any_two_future_unit_normals_to_the_same_actual_spacelike_three_plane_are_the_same_vector
 (B:ChartBilinear)(V:Ix3→E)(T n m:E)
 (pos:∀b:Tangent,b≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) b)
 (on₀:∀i,B n (V i)=0)(un₀:B n n= -1)(fn₀:B n T<0)
 (on₁:∀i,B m (V i)=0)(un₁:B m m= -1)(fn₁:B m T<0):m=n:=by
 classical
 obtain ⟨c,b,rep⟩:=c30rTod6_three_genuinely_spacelike_columns_and_their_actual_unit_normal_span_the_whole_physical_tangent_space B V n pos on₀ un₀ m
 let W:E:=∑i:Ix3,b i • V i
 have ow:B n W=0:=by simp only [W,map_sum,map_smul,on₀,smul_zero,Finset.sum_const_zero]
 have om:B m W=0:=by simp only [W,map_sum,map_smul,on₁,smul_zero,Finset.sum_const_zero]
 have r:m=c • n+W:=rep
 rw [r,map_add,_root_.add_apply,map_smul,_root_.smul_apply,ow,smul_zero,zero_add] at om
 have sq:B W W=spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) b:=by
  unfold spinPhysicalQuadratic
  simp only [W,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change b j*(b i*B (V i) (V j))=B (V i) (V j)*b i*b j
  ring
 have b0:b=0:=by
  by_contra ne
  exact (pos b ne).ne' (sq.symm.trans om)
 have r':m=c • n:=by simpa only [W,b0,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] using r
 have cp:0<c:=by
  rw [r',map_smul,_root_.smul_apply,smul_eq_mul] at fn₁
  by_contra! h
  exact fn₁.not_ge (mul_nonneg_of_nonpos_of_nonpos h fn₀.le)
 rw [r'] at un₁
 simp only [map_smul,_root_.smul_apply,smul_eq_mul,un₀] at un₁
 have f:(c-1)*(c+1)=0:=by nlinarith only [un₁]
 have c1:c=1:=sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (add_pos cp zero_lt_one).ne')
 simpa only [c1,one_smul] using r'

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
theorem c30rTod6_the_original_time_oriented_normal_on_one_actual_graph_is_exclusively_its_physically_chosen_unit_normal
 (H:ClassificationInput (M:=M) (S:=S))(y:M)(V:Ix3→TVec y)(n m:TVec y)
 (pos:∀b:Tangent,b≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (H.g y) V) b)
 (on₀:∀i,H.g y n (V i)=0)(un₀:H.g y n n= -1)(fn₀:FutureCausal H.g H.timeDirection y n)
 (on₁:∀i,H.g y m (V i)=0)(un₁:H.g y m m= -1)(fn₁:FutureCausal H.g H.timeDirection y m):m=n:=
 c30rTod6_any_two_future_unit_normals_to_the_same_actual_spacelike_three_plane_are_the_same_vector
 (H.g y) V (H.timeDirection y) n m pos on₀ un₀ fn₀.2 on₁ un₁ fn₁.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_time_oriented_normal_on_one_actual_graph_is_exclusively_its_physically_chosen_unit_normal
