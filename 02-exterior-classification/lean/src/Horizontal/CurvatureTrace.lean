import C30RSeatHorizontalAmbientShape
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- With the zero normal row supplied by differentiating the physical
unit normal in EVERY direction, the ambient square trace is read on
the horizontal block even when the measured frame is not orthonormal. -/
theorem c30rSquareInPhysicalNormalFrame (G C D:R4) (h k:Matrix Ix3 Ix3 ℝ) (inv:IsUnit h.det)
    (gram:C.transpose*G*C=actualGraphOneAxisBlock (-1) h)
    (un:∀j,(C.transpose*G*D*C) 0 j=0)
    (ta:∀i j:Ix3,(C.transpose*G*D*C) i.succ j.succ=k i j):
    (D*D).trace=((h⁻¹*k)*(h⁻¹*k)).trace := by
  have det:(C.transpose*G*C).det≠0:=by
    rw [gram,actualGraph_one_axis_block_exact_determinant]
    exact mul_ne_zero (by norm_num) (isUnit_iff_ne_zero.mp inv)
  have cU:IsUnit C.det:=by
    apply isUnit_iff_ne_zero.mpr;intro c;rw [Matrix.det_mul,c,mul_zero] at det;exact det rfl
  let W:=C⁻¹*D*C
  let Y:=C.transpose*G*D*C
  let P:=actualGraphOneAxisBlock (-1) (h⁻¹)
  have pin:P*(C.transpose*G*C)=1:=by
    rw [gram,actualGraph_one_axis_block_multiplies_the_two_own_blocks,Matrix.nonsing_inv_mul h inv]
    norm_num [actualGraph_one_axis_block_identity]
  have eq:(C.transpose*G*C)*W=Y:=by
    dsimp only [W,Y]
    calc
      _=((C.transpose*G)*(C*C⁻¹))*D*C:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [Matrix.mul_nonsing_inv C cU,Matrix.mul_one]
  have wy:W=P*Y:=by rw [←eq,←Matrix.mul_assoc,pin,Matrix.one_mul]
  have top(j:Ix4):W 0 j=0:=by
    rw [wy];change (∑i:Ix4,P 0 i*Y i j)=0;rw [Fin.sum_univ_succ];simp [P,Y,actualGraphOneAxisBlock,un]
  have lower(i j:Ix3):W i.succ j.succ=(h⁻¹*k) i j:=by
    rw [wy];change (∑l:Ix4,P i.succ l*Y l j.succ)=_;rw [Fin.sum_univ_succ,Matrix.mul_apply]
    simp [P,Y,actualGraphOneAxisBlock,ta]
  have w2:W*W=C⁻¹*(D*D)*C:=by
    dsimp only [W]
    calc
      _=C⁻¹*D*(C*C⁻¹)*D*C:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [Matrix.mul_nonsing_inv C cU,Matrix.mul_one];simp only [Matrix.mul_assoc]
  have tr:(W*W).trace=(D*D).trace:=by
    rw [w2,Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.mul_nonsing_inv C cU,Matrix.one_mul]
  rw [←tr,Matrix.trace,Fin.sum_univ_succ]
  change (W*W) 0 0+(∑i:Ix3,(W*W) i.succ i.succ)=_
  have t₀:(W*W) 0 0=0:=by simp [Matrix.mul_apply,top]
  rw [t₀,zero_add]
  apply Finset.sum_congr rfl;intro i hi;change (W*W) i.succ i.succ=((h⁻¹*k)*(h⁻¹*k)) i i
  rw [Matrix.mul_apply,Fin.sum_univ_succ];simp only [top,mul_zero,zero_add,lower,Matrix.mul_apply]

/-- In Lorentz geometry the twist contributes with a MINUS sign
against its positive two-form norm.  In arbitrary spatial coordinates
this is expressed as the trace of its skew endomorphism squared. -/
theorem c30rHorizontalMetricTraceSplitsItsSkew (J K B:Matrix Ix3 Ix3 ℝ) (N:ℝ)
    (js:J.transpose=J) (ks:K.transpose=K) (ba:B.transpose= -B):
    ((J*(K+(N/2) • B))*(J*(K+(N/2) • B))).trace =
      ((J*K)*(J*K)).trace + (N/2)^2*((J*B)*(J*B)).trace := by
  have cross:((J*K)*(J*B)).trace=0:=by
    have t:((J*K)*(J*B)).trace= -((J*K)*(J*B)).trace:=by
      calc
        _=(((J*K)*(J*B)).transpose).trace:=(Matrix.trace_transpose _).symm
        _= -(((B*J)*(K*J)).trace):=by simp only [Matrix.transpose_mul,js,ks,ba,Matrix.neg_mul,Matrix.trace_neg]
        _= -((J*K)*(J*B)).trace:=by
          congr 1
          calc
            _=(B*(J*(K*J))).trace:=by rw [Matrix.mul_assoc]
            _=((J*(K*J))*B).trace:=Matrix.trace_mul_comm _ _
            _=_:=by simp only [Matrix.mul_assoc]
    linarith
  have cross':((J*B)*(J*K)).trace=0:=by rw [Matrix.trace_mul_comm,cross]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,cross,cross',mul_zero,add_zero,zero_add];ring

#print axioms c30rSquareInPhysicalNormalFrame
#print axioms c30rHorizontalMetricTraceSplitsItsSkew
end
end EMClassification.Tod4


