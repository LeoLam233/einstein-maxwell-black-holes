import C30RSeatHorizontalRegisteredRank
import C30RSeatHorizontalMetricJets
import TOD4_HORIZONTAL_SHARP_ACTUAL_LORENTZ_FRAME_R3
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rGenuineThirdRootCube (L:ℝ) (lp:0<L):
    (L^(1/3:ℝ))^3=L := by
  calc
    _=L^(1/3:ℝ)*L^(1/3:ℝ)*L^(1/3:ℝ):=by ring
    _=L^((1/3:ℝ)+(1/3:ℝ)+(1/3:ℝ)):=by rw [Real.rpow_add lp,Real.rpow_add lp]
    _=L:=by norm_num

/-- For every actual rank primitive and the same input fields the
four-dimensional volume price is independent of the primitive:
rho(g')=L^(1/3)rho(g sharp). No field equation or PDE needed. -/
theorem c30rRegisteredFourVolumeIsSharpVolume (g:R4) (T v:V4) (D ell:ℝ) (dp:0<D)
    (sy:g.transpose=g) (qp:0<sharpQ ell (sharpNorm g T)) (normal:(∑ i,T i*v i)=1-D) :
    let L:=D/sharpQ ell (sharpNorm g T)
    let G:=horizontalSharpMetric g T ell (L^(-(2/3):ℝ)*D)
    let A:=actualRankMetric g T v D
    A.det=(L^(1/3:ℝ))^2 * G.det ∧ Real.sqrt |A.det|=L^(1/3:ℝ)*Real.sqrt |G.det| := by
  intro L G A
  let q:=sharpQ ell (sharpNorm g T)
  let c:=L^(1/3:ℝ)
  have lp:0<L:=div_pos dp qp
  have cp:0<c:=Real.rpow_pos_of_pos lp _
  have c3:c^3=L:=c30rGenuineThirdRootCube L lp
  have qn:q≠0:=qp.ne'
  have DQ:D=L*q:=by change D=D/q*q;rw [div_mul_cancel₀ _ qn]
  have fr:L^(-(2/3):ℝ)=c/L:=by
    rw [show -(2/3:ℝ)=(1/3:ℝ)-1 by ring,Real.rpow_sub lp,Real.rpow_one]
  have amount:L^(-(2/3):ℝ)*D=c*q:=by rw [fr,DQ];field_simp [lp.ne']
  have price:A.det=c^2*G.det:=by
    change (actualRankMetric g T v D).det=c^2*(horizontalSharpMetric g T ell (L^(-(2/3):ℝ)*D)).det
    rw [actual_rank_metric_det g T v D dp.ne' normal,horizontalSharp_actual_determinant _ _ _ _ sy qp.ne',amount,DQ,←c3]
    change (c^3*q)^2*g.det=c^2*((c*q)^4*(q⁻¹)^2*g.det)
    field_simp [qn] <;> ring
  refine ⟨price,?_⟩
  rw [price,abs_mul,abs_of_nonneg (sq_nonneg c),Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq cp.le]

#print axioms c30rRegisteredFourVolumeIsSharpVolume
end
end EMClassification.Tod4
