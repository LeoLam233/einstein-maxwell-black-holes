import C30RLead14RegraphPressureR3

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- A genuine old normal transported to one local regular
receiving graph already gives its pressure. No off-graph
extension, second unit normal, or conormal assumption is
required. The normal is the same one used in the Lorentzian
angle estimate. -/
theorem c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
    (G:Cov2)(w:SpaceModel→ℝ)(x:SpaceModel)(ws:DifferentiableAt ℝ w x)(N:SpaceTimeModel):
    let j:=actualGraphTiltedRepackImmersion w
    let q:=j x
    let p:=actualGraphVerticalPhysicalSlope w
    let L:= -chartB G q N (eAxis 0)
    (G q).transpose=G q→IsUnit (G q).det→chartB G q N N= -1→
    (∀a,chartB G q N (fderiv ℝ j x a)=0) → 0<L →
    stationaryGraphPressure G p q=L⁻¹^2 ∧ stationaryGraphNormalCoord G p q=N ∧
      stationaryGraphPressure G p q*L^2=1 :=by
  intro j q p L S D unit ort Lp
  have J(z:SpaceModel):fderiv ℝ j x z=actualAxisRepack.symm (fderiv ℝ w x z,z):=by
    change fderiv ℝ (actualAxisRepack.symm∘fun y:SpaceModel=>(w y,y)) x z=_
    have df:HasFDerivAt (fun y:SpaceModel=>(w y,y))
        ((fderiv ℝ w x).prod (ContinuousLinearMap.id ℝ SpaceModel)) x:=
      ws.hasFDerivAt.prodMk (hasFDerivAt_id x)
    have d:=actualAxisRepack.symm.hasFDerivAt.comp x df
    exact congrArg (fun A:SpaceModel→L[ℝ]SpaceTimeModel=>A z) d.fderiv
  have axis:actualAxisRepack.symm (1,0)=eAxis 0:=by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply,actual_axisRepack_axis0]
  have pval(a:Ix3):p q a=fderiv ℝ w x (endUnitAxis a):=by
    change (actualGraphFullJetDisplay w (actualAxisRepack (actualAxisRepack.symm (w x,x))).2).2.2.ofLp a=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w x a
  have low(v:SpaceTimeModel):chartB G q N v=
      -L*(∑ i:Ix4,actualFillingTimeGraphConormal (p q) i*v i):=by
    let z:=actualAxisRepack v
    have turn:actualAxisRepack.symm z=v:=actualAxisRepack.symm_apply_apply v
    have e:(∑ i:Ix4,actualFillingTimeGraphConormal (p q) i*v i)=z.1-fderiv ℝ w x z.2:=by
      rw [show p q=(fun a=>fderiv ℝ w x (endUnitAxis a)) from funext pval,←turn]
      exact c30rLead14_actual_graph_conormal_coordinates_read_native_derivative w x z
    have split:v=(z.1-fderiv ℝ w x z.2) • eAxis 0+fderiv ℝ j x z.2:=by
      rw [J,←axis,←map_smul,←map_add,←turn]
      congr 1
      ext <;> simp
    rw [e,split,map_add,map_smul,smul_eq_mul,ort z.2,add_zero]
    dsimp only [L]
    ring
  obtain ⟨pressure,same⟩:=c30rLead14_true_unit_normal_determines_its_tilted_pressure_exactly
    G p q N S D L Lp unit low
  refine ⟨pressure,same,?_⟩
  rw [pressure,←mul_pow,inv_mul_cancel₀ Lp.ne',one_pow]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
