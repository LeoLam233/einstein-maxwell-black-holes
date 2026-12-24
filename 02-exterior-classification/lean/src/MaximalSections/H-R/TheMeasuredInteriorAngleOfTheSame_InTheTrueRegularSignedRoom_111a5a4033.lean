import C30RTod5TheSameTrueBoundedGraphAngleControlsItsOrdinaryRegularSpatialColumnsWithoutAssumingTheyAreOrthogonalToTheOldObserverR3
import C30RTod5TheOriginalTransportedUnitNormalOfTheSameFiniteRegraphPaysItsTrueRegularPressureWithoutAnIndependentNormalFieldR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- On the positive part of the same original regular finite graph,
its measured angle supplies the genuine gradient ball and a strict
pressure floor for its actual first jet, with its own transported
normal. This is the input for an elliptic pressure chamber and does
not assert a derivative at the reflecting plane. -/
theorem c30rTod5_the_same_regular_finite_half_graph_needs_only_its_own_measured_angle_to_pay_its_actual_first_jet_and_pressure
    (G:Cov2)(w:SpaceModel→ℝ)(x:SpaceModel)(N V:SpaceTimeModel)
    (M b d a c:ℝ)(bp:0<b)(dp:0<d)(a0:0≤a)(c0:0≤c)
    (ws:DifferentiableAt ℝ w x):
    let j:=actualGraphTiltedRepackImmersion w
    let q:=j x
    let B:=chartB G q
    let K:=eAxis 0
    let X:=fun i:Ix3=>actualAxisRepack.symm (0,endUnitAxis i)
    (G q).transpose=G q→IsUnit (G q).det→
    (∀u v,B u v=B v u)→
    (∀u:SpaceTimeModel,B u u<0→∀v:SpaceTimeModel,B u v=0→v≠0→0<B v v)→
    B N N= -1→B V V= -1→-B V N∈Icc 1 M→
    b^2≤ -B K K→|B V K|≤d→B N K<0→
    (∀i,|B V (X i)|≤a ∧ B (X i) (X i)+(B V (X i))^2≤c^2)→
    (∀r,B N (fderiv ℝ j x r)=0)→
    (∀i:Ix3,|(actualGraphFullJetDisplay w x).2.2 i|≤M*(c+a)/b) ∧
    ‖(actualGraphFullJetDisplay w x).2.2‖≤3*(M*(c+a)/b) ∧
    (2*M*d)⁻¹^2 ≤ stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) q ∧
    stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) q=N:=by
  intro j q B K X sym gu gSym gPos n v angle tb tv fut price ort
  let D:=actualGraphFullJetDisplay w x
  let S:=M*(c+a)/b
  let Z:= -B N K
  have Zp:0<Z:=neg_pos.mpr fut
  have M0:0<M:=zero_lt_one.trans_le (angle.1.trans angle.2)
  have t:=c30rTod5_the_same_physical_angular_bound_pays_the_regular_graph_slopes_even_when_the_old_observer_has_a_boost
    B gSym gPos V N K v n M b d bp dp.le angle tb tv
  have vert:actualAxisRepack.symm (1,0)=K:=by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    exact actual_axisRepack_axis0.symm
  have column(i:Ix3):fderiv ℝ j x (endUnitAxis i)=D.2.2 i • K+X i:=by
    rw [show fderiv ℝ j x (endUnitAxis i)=
      actualAxisRepack.symm (fderiv ℝ w x (endUnitAxis i),endUnitAxis i) from
      actualGraph_same_tilted_repack_immersion_true_differential w x (endUnitAxis i) ws]
    rw [←vert,show X i=actualAxisRepack.symm (0,endUnitAxis i) from rfl,←map_smul,←map_add]
    congr 1
    rw [show D.2.2 i=fderiv ℝ w x (endUnitAxis i) from actualGraph_same_regraph_actual_slope_in_Appendix_axis w x i]
    ext <;> simp
  have sb(i:Ix3):|D.2.2 i|≤S:=
    t.2.2 (X i) a c (D.2.2 i) a0 c0 (price i).1 (price i).2
      ((column i) ▸ ort (endUnitAxis i))
  have normAxis(i:Ix3):‖endUnitAxis i‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have nb:‖D.2.2‖≤3*S:=calc
    _=‖∑i:Ix3,D.2.2 i • endUnitAxis i‖:=congrArg norm (sum_smul_endUnitAxis D.2.2).symm
    _≤∑i:Ix3,‖D.2.2 i • endUnitAxis i‖:=norm_sum_le _ _
    _≤∑_i:Ix3,S:=Finset.sum_le_sum (fun i _=>by
      rw [norm_smul,normAxis,Real.norm_eq_abs,mul_one]
      exact sb i)
    _=3*S:=by simp
  have zB:Z≤2*M*d:=by
    dsimp only [Z]
    simpa only [abs_of_neg fut] using t.2.1
  have phys:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
    G w x ws N sym gu n ort Zp
  refine ⟨sb,nb,?_,phys.2.1⟩
  rw [phys.1]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) (inv_anti₀ Zp zB) 2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_regular_finite_half_graph_needs_only_its_own_measured_angle_to_pay_its_actual_first_jet_and_pressure
