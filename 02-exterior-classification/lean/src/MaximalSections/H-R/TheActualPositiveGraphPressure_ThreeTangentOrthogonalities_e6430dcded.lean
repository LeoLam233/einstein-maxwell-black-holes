import C30RTod5TheOriginalTransportedUnitNormalOfTheSameFiniteRegraphPaysItsTrueRegularPressureWithoutAnIndependentNormalFieldR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The pressure read from the actual tilted roof gives the complete
unit normal of that same roof. The future row and the three tangent
orthogonalities are not extra properties of a chosen observer. -/
theorem c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
    (G:Cov2)(w:V→ℝ)(x:V)(ws:DifferentiableAt ℝ w x):
    let j:=actualGraphTiltedRepackImmersion w
    let q:=j x
    let p:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord G p q
    let P:=stationaryGraphPressure G p q
    (G q).transpose=G q→IsUnit (G q).det→0<P→
    chartB G q n n= -1 ∧ chartB G q n (eAxis 0)<0 ∧
      ∀a:V,chartB G q n (fderiv ℝ j x a)=0:=by
  intro j q p n P sy det pp
  let A:=actualFillingTimeGraphConormal (p q)
  let M:=G q
  let s:=Real.sqrt P
  have sp:0<s:=Real.sqrt_pos.mpr pp
  have s2:s^2=P:=Real.sq_sqrt pp.le
  have N: n.ofLp=(-s⁻¹) • (M⁻¹).mulVec A:=by
    funext i
    change stationaryGraphNormalCoord G p q i=_
    rw [actualFilling_true_normal_same_full_conormal_raised G p q i]
    change -((M⁻¹).mulVec A i)/s=(-s⁻¹)*((M⁻¹).mulVec A i)
    rw [div_eq_mul_inv]
    ring
  have axis(i:Ix4):chartB G q n (eAxis i)=(-s⁻¹)*A i:=by
    rw [c30rLead14_same_metric_pair_reads_the_lowered_normal_axis G q n sy i,N,
      Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ det,Matrix.one_mulVec]
    rfl
  have all(a:E):chartB G q n a=(-s⁻¹)*(∑i:Ix4,A i*a i):=by
    conv_lhs => rw [←sum_smul_eAxis a]
    simp only [map_sum,map_smul,smul_eq_mul,axis,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have mul:(∑i:Ix4,A i*n i)=(-s⁻¹)*(A ⬝ᵥ (M⁻¹).mulVec A):=by
    change (∑i:Ix4,A i*n.ofLp i)=_
    rw [N,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change A i*((-s⁻¹)*((M⁻¹).mulVec A i))=_
    ring
  have si:(M⁻¹).transpose=M⁻¹:=by
    change ((G q)⁻¹).transpose=(G q)⁻¹
    rw [Matrix.transpose_nonsing_inv,sy]
  have Q:P= -(A ⬝ᵥ (M⁻¹).mulVec A):=actualFilling_true_pressure_same_full_conormal_quadratic G p q si
  have unit:chartB G q n n= -1:=by
    rw [all,mul,show (A ⬝ᵥ (M⁻¹).mulVec A)= -P by linarith only [Q]]
    rw [←s2]
    field_simp [sp.ne'] <;> ring
  have future:chartB G q n (eAxis 0)<0:=by
    rw [axis,show A 0=1 from rfl,mul_one]
    exact neg_lt_zero.mpr (inv_pos.mpr sp)
  have ort(a:V):chartB G q n (fderiv ℝ j x a)=0:=by
    rw [all,actualGraph_same_tilted_repack_immersion_true_differential w x a ws]
    have same(i:Ix3):p q i=fderiv ℝ w x (endUnitAxis i):=by
      change (actualGraphFullJetDisplay w (actualAxisRepack (actualAxisRepack.symm (w x,x))).2).2.2 i=_
      rw [actualAxisRepack.apply_symm_apply]
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w x i
    have zero:(∑i:Ix4,A i*(actualAxisRepack.symm (fderiv ℝ w x a,a)) i)=0:=by
      unfold A
      rw [show p q=(fun k=>fderiv ℝ w x (endUnitAxis k)) from funext same,
        c30rLead14_actual_graph_conormal_coordinates_read_native_derivative w x]
      exact sub_self _
    rw [zero,mul_zero]
  exact ⟨unit,future,ort⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
