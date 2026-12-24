import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_PRESSURE_TRANSPORT_R3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The same physical graph conormal, written in its true scaled
metric, gives the original pressure sign and the same oriented
normal up to the single positive metric scale. The scale of the
defining function itself cancels, so the statement also applies
when the physical clock is normalized before zooming the end. -/
theorem c30rTod5_the_actual_scaled_graph_pressure_and_normal_transport_with_only_the_literal_conormal_and_the_same_metric_scale
    (G H:Cov2)(x y:SpaceTimeModel)(p q:GraphSlopeField)
    (J K:Matrix Ix4 Ix4 ℝ)(a c:ℝ)(ha:0<a)(hc:0<c)(jk:J*K=1)
    (symG:((G x)⁻¹).transpose=(G x)⁻¹)
    (symH:((H y)⁻¹).transpose=(H y)⁻¹)
    (metric:(H y)⁻¹=a^2 • (K*((G x)⁻¹)*K.transpose))
    (differential:actualFillingTimeGraphConormal (q y)=
      c • (J.transpose.mulVec (actualFillingTimeGraphConormal (p x))))
    (ps:0<stationaryGraphPressure H q y):
    0<stationaryGraphPressure G p x ∧
    stationaryGraphPressure H q y=a^2*c^2*stationaryGraphPressure G p x ∧
    J.mulVec (fun i=>stationaryGraphNormalCoord H q y i)=
      a • (fun i=>stationaryGraphNormalCoord G p x i):=by
  let Q:=(G x)⁻¹
  let R:=(H y)⁻¹
  let u:=actualFillingTimeGraphConormal (p x)
  let v:=actualFillingTimeGraphConormal (q y)
  let P:=stationaryGraphPressure G p x
  let S:=stationaryGraphPressure H q y
  have rr:R=a^2 • (K*Q*K.transpose):=metric
  have vv:v=c • J.transpose.mulVec u:=differential
  obtain ⟨base,scalar⟩:=actualFilling_stationary_norm_pressure_transport J K Q u jk
  have raise:R.mulVec v=(a^2*c) • (K.mulVec (Q.mulVec u)):=by
    rw [rr,vv,Matrix.smul_mulVec,Matrix.mulVec_smul,base,smul_smul]
  have dot(s t:ℝ)(a b:Ix4→ℝ):(s • a) ⬝ᵥ (t • b)=(s*t)*(a ⬝ᵥ b):=by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have px:P= -(u ⬝ᵥ Q.mulVec u):=actualFilling_true_pressure_same_full_conormal_quadratic G p x symG
  have py:S= -(v ⬝ᵥ R.mulVec v):=actualFilling_true_pressure_same_full_conormal_quadratic H q y symH
  have relation:S=a^2*c^2*P:=by
    rw [py,raise,vv,dot,actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,jk,Matrix.one_mulVec,px]
    ring
  have pp:0<P:=(mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hc))).mp (relation ▸ ps)
  have sqrtprice:Real.sqrt S=a*c*Real.sqrt P:=by
    rw [relation,show a^2*c^2=(a*c)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg ha.le hc.le)]
  have left:(fun i=>stationaryGraphNormalCoord H q y i)=
      (-1/Real.sqrt S) • R.mulVec v:=by
    funext i
    rw [actualFilling_true_normal_same_full_conormal_raised]
    change -(R.mulVec v i)/Real.sqrt S=(-1/Real.sqrt S)*(R.mulVec v i)
    ring
  have right:(fun i=>stationaryGraphNormalCoord G p x i)=
      (-1/Real.sqrt P) • Q.mulVec u:=by
    funext i
    rw [actualFilling_true_normal_same_full_conormal_raised]
    change -(Q.mulVec u i)/Real.sqrt P=(-1/Real.sqrt P)*(Q.mulVec u i)
    ring
  refine ⟨pp,relation,?_⟩
  rw [left,right,Matrix.mulVec_smul,raise,Matrix.mulVec_smul,Matrix.mulVec_mulVec,jk,Matrix.one_mulVec,sqrtprice]
  simp only [smul_smul]
  congr 1
  field_simp [ha.ne',hc.ne',(Real.sqrt_pos.2 pp).ne']
  <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_scaled_graph_pressure_and_normal_transport_with_only_the_literal_conormal_and_the_same_metric_scale
