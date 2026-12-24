import C30RLead14OrbitBridgeR4
import TOD4_GRAPH_ACTUAL_TILTED_PHYSICAL_NORMAL_UNIT

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The stationary column in the fixed tilted coordinates is precisely
(1,-v). Pairing the physical unit normal with that column reads the old
projection Jacobian numerator, not the normal angle with the tilted
vertical. -/
theorem c30rLead14_true_tilted_lapse_reads_projection_numerator
    (G : ℝ → Cov2) (s : ℝ) (v : SpaceModel) (w : SpaceModel → ℝ) (x : SpaceModel)
    (S : (G s (actualGraphTiltedRepackImmersion w x)).transpose =
      G s (actualGraphTiltedRepackImmersion w x))
    (D : IsUnit (G s (actualGraphTiltedRepackImmersion w x)).det) :
    c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
      (s,actualGraphFullJetDisplay w x) =
        (1+fderiv ℝ w x v)/Real.sqrt (actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w x)) := by
  let z := actualGraphTiltedRepackImmersion w x
  let p := actualGraphVerticalPhysicalSlope w
  let a := actualFillingTimeGraphConormal (p z)
  let T := actualGraphAffineTiltedKillingColumn v
  have E : stationaryGraphPressure (G s) p z =
      actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w x) := by
    unfold p z actualGraphNativeFullJetPressure actualGraphNativeFullJetEvent actualGraphFullJetDisplay
      actualGraphTiltedRepackImmersion actualGraphVerticalPhysicalSlope stationaryGraphPressure
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have T0 : T 0=1 := rfl
  have TS (k : Ix3) : T k.succ = -(v k) := rfl
  have PS (k : Ix3) : p z k=fderiv ℝ w x (endUnitAxis k) := by
    unfold p z actualGraphTiltedRepackImmersion actualGraphVerticalPhysicalSlope
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w x k
  have value : (∑ j : Ix4,a j*T j)=1+fderiv ℝ w x v := by
    rw [Fin.sum_univ_succ]
    simp only [a,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,T0,TS,mul_one,
      neg_mul_neg,PS]
    have Q := congrArg (fderiv ℝ w x) (sum_smul_endUnitAxis v)
    simp only [map_sum,map_smul,smul_eq_mul] at Q
    rw [←Q]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [c30rLead14_joint_signed_lapse_reads_the_same_physical_graph]
  change -chartB (G s) z (stationaryGraphNormalCoord (G s) p z) T=_
  rw [actualGraph_written_same_physical_normal_lowering (G s) p z S D T]
  change -(-(∑ j : Ix4,a j*T j)/Real.sqrt (stationaryGraphPressure (G s) p z))=_
  rw [neg_div,neg_neg,value,E]

private def c30rLead14_projectionDifferential (v : SpaceModel) (a : SpaceModel →L[ℝ] ℝ) :
    SpaceModel →L[ℝ] SpaceModel :=
  ContinuousLinearMap.id ℝ SpaceModel + a.smulRight v

private def c30rLead14_projectionInverseDifferential (v : SpaceModel) (a : SpaceModel →L[ℝ] ℝ) :
    SpaceModel →L[ℝ] SpaceModel :=
  ContinuousLinearMap.id ℝ SpaceModel - (1 + a v)⁻¹ • a.smulRight v

/-- Rank-one inverse of the original stationary projection. The inverse
and its norm price are supplied by this derivative itself. -/
theorem c30rLead14_affine_projection_derivative_and_exact_inverse
    (v : SpaceModel) (a : SpaceModel →L[ℝ] ℝ) (C : 1+a v ≠ 0) :
    ∃ J : SpaceModel ≃L[ℝ] SpaceModel,
      (∀ y,J y=y+(a y) • v) ∧
      (∀ y,J.symm y=y-((1+a v)⁻¹*a y) • v) ∧
      ‖J.symm.toContinuousLinearMap‖≤1+|(1+a v)⁻¹| *‖a‖*‖v‖ := by
  let f := c30rLead14_projectionDifferential v a
  let g := c30rLead14_projectionInverseDifferential v a
  let c := 1 + a v
  have cN : c ≠ 0 := C
  have fE (x : SpaceModel) : f x=x+a x • v := rfl
  have gE (x : SpaceModel) : g x=x-(c⁻¹*a x) • v := by
    simp only [g,c30rLead14_projectionInverseDifferential,c,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
      smul_smul]
  have left (x : SpaceModel) : g (f x)=x := by
    simp only [gE,fE,map_add,map_smul,smul_eq_mul]
    have E : c⁻¹*(a x+a x*a v)=a x := by
      unfold c
      field_simp [C]
      <;> ring
    rw [E,add_sub_cancel_right]
  have right (x : SpaceModel) : f (g x)=x := by
    simp only [fE,gE,map_sub,map_smul,smul_eq_mul]
    have E : a x-c⁻¹*a x*a v=c⁻¹*a x := by
      unfold c
      field_simp [C]
      <;> ring
    rw [E,sub_add_cancel]
  let J : SpaceModel ≃L[ℝ] SpaceModel :=
    { toFun := f
      invFun := g
      left_inv := left
      right_inv := right
      map_add' := map_add f
      map_smul' := map_smul f
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  refine ⟨J,fE,gE,?_⟩
  change ‖g‖≤1+|c⁻¹| *‖a‖*‖v‖
  apply ContinuousLinearMap.opNorm_le_bound g (by positivity)
  intro y
  rw [gE]
  calc
    _ ≤ ‖y‖ + ‖(c⁻¹*a y) • v‖ := norm_sub_le _ _
    _ = ‖y‖ + |c⁻¹| *‖a y‖*‖v‖ := by rw [norm_smul,norm_mul,Real.norm_eq_abs]
    _ ≤ ‖y‖ + |c⁻¹| *(‖a‖*‖y‖)*‖v‖ := by gcongr; exact a.le_opNorm y
    _ = _ := by ring

set_option maxHeartbeats 0 in
/-- The lower bound on the true old lapse and the old pressure margin
give the exact inverse spatial derivative and a uniform analytic price.
This removes an independent inverse-Jacobian estimate from the
stationary-graph return. -/
theorem c30rLead14_positive_physical_lapse_pays_the_actual_stationary_projection_inverse
    (G : ℝ → Cov2) (s : ℝ) (v : SpaceModel) (w : SpaceModel → ℝ) (x : SpaceModel)
    (W : DifferentiableAt ℝ w x)
    (S : (G s (actualGraphTiltedRepackImmersion w x)).transpose =
      G s (actualGraphTiltedRepackImmersion w x))
    (D : IsUnit (G s (actualGraphTiltedRepackImmersion w x)).det)
    (m e : ℝ) (m₀ : 0<m) (e₀ : 0<e)
    (p : m≤actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w x))
    (lo : e≤c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
      (s,actualGraphFullJetDisplay w x)) :
    ∃ J : SpaceModel ≃L[ℝ]SpaceModel,
      HasFDerivAt (fun y=>y+w y • v) J.toContinuousLinearMap x ∧
      ‖J.symm.toContinuousLinearMap‖≤1+(e*Real.sqrt m)⁻¹*‖fderiv ℝ w x‖*‖v‖ := by
  let a := fderiv ℝ w x
  let c := 1+a v
  let P := actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w x)
  have pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr (m₀.trans_le p)
  have cc : e*Real.sqrt m≤c := by
    have eq := c30rLead14_true_tilted_lapse_reads_projection_numerator G s v w x S D
    have lo' : e≤c/Real.sqrt P := lo.trans_eq eq
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt p) e₀.le).trans ((le_div_iff₀ pos).mp lo')
  have c0 : 0<c := (mul_pos e₀ (Real.sqrt_pos.mpr m₀)).trans_le cc
  obtain ⟨J,JJ,_,bound⟩ := c30rLead14_affine_projection_derivative_and_exact_inverse v a c0.ne'
  have dt : HasFDerivAt (fun y=>y+w y • v) (c30rLead14_projectionDifferential v a) x :=
    (hasFDerivAt_id x).add (W.hasFDerivAt.smul_const v)
  have JE : c30rLead14_projectionDifferential v a=J.toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun y => (JJ y).symm)
  refine ⟨J,JE ▸ dt,bound.trans ?_⟩
  rw [abs_of_pos (inv_pos.mpr c0)]
  have inv : c⁻¹≤(e*Real.sqrt m)⁻¹ :=
    inv_le_inv₀ c0 (mul_pos e₀ (Real.sqrt_pos.mpr m₀)) |>.2 cc
  gcongr

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_tilted_lapse_reads_projection_numerator
#print axioms EMClassification.Tod4.c30rLead14_affine_projection_derivative_and_exact_inverse
#print axioms EMClassification.Tod4.c30rLead14_positive_physical_lapse_pays_the_actual_stationary_projection_inverse
