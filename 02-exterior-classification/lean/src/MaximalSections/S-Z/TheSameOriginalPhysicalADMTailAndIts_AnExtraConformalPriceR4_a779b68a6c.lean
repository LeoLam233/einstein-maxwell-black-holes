import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import C30RTod5TheSameFinalPhysicalContactGraphPaysItsOwnWeakJetsInTheOriginalUnitHarmonicMarkR4
import C30RTod5TheTrueOriginalOrbitInverseAndConnectionKeepTheSameLogarithmicCartesianJetR2
import C30RTod5TheActualHarmonicPointDerivativeBudgetPaysAllFlatSourceSlotsBeforeAnyPhysicalADMSubstitution
import C30RTod5TheRealRestTimeWrittenSlicePaysItsExactPhysicalFlatSourceWithoutExpandingTheADMTensor
import _native_ldh_flux_15.C30RSeatFluxSameOriginalADMSuppliesTrueGraphCoefficientJets

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

/-- The original physical zero-sharp density determines the real flat
source on the same original harmonic tail.  Its logarithmic power is
paid by the actual derivative of the original conformal quotient,
rather than put into the height as a new asymptotic assumption. -/
theorem c30rTod5_the_same_original_raw_ADM_fields_and_the_given_physical_height_pay_their_flat_source
    (N:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<N.sameADMMass)
    (v:SpaceModel→ℝ)(R A:ℝ)(R1:1≤R)(A0:0≤A):
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    (∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ v x ∧
      (∀i j,|graphCoreHessian v x i j|≤A*‖x‖^(-(5/2):ℝ)) ∧
      actualSpatialCoordinateDivergence (fun y i=>actualOuterNativePressureRow (γ y) (Λ y)
        (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x=0)→
    RestActualExteriorFirstJetRate v (1/2:ℝ)→
    ∃ T≥R,∃ B≥0,∀x:SpaceModel,T<‖x‖→
      |graphCoreLaplacian v x|≤B*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ)):=by
  intro C Z ψ U f d Λ σ γ θ height first
  obtain ⟨Rf,Gf,Gf0,_,vf⟩:=first
  obtain ⟨Rs,Rs1,Gs,Gs1,coeff⟩:=
    Tod3.C30RSeatFlux.the_same_original_ADM_Ernst_and_physical_shift_supply_the_actual_graph_coefficients_in_every_raw_cartesian_direction H τ N mp
  obtain ⟨Rg,Gg,Gg0,geom⟩:=rest_actual_same_physical_orbit_gamma_log_first_jet N.critical N.cutDomain
  obtain ⟨Rp,Rp1,_,_,gs,_,_,_,floors⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors N mp
  obtain ⟨L,L0,_,small⟩:=actualOuter_original_log_weight_has_sublinear_tail 2
  let K:=2+A+Gf+Gs+Gg
  have Gs0:0≤Gs:=zero_le_one.trans Gs1
  have K1:1≤K:=by dsimp only [K];linarith only [A0,Gf0,Gs1,Gg0]
  have K0:0≤K:=zero_le_one.trans K1
  have KA:A≤K:=by dsimp only [K];linarith only [Gf0,Gs1,Gg0]
  have Kf:Gf≤K:=by dsimp only [K];linarith only [A0,Gs1,Gg0]
  have Ks:Gs≤K:=by dsimp only [K];linarith only [A0,Gf0,Gg0]
  have Kg:Gg≤K:=by dsimp only [K];linarith only [A0,Gf0,Gs1]
  have K2:2≤K:=by dsimp only [K];linarith only [A0,Gf0,Gs1,Gg0]
  let J:=c30rTod5FlatTailJetAmplitude K
  have KJ:K≤J:=by change K≤64*K;linarith only [K0]
  have J1:1≤J:=K1.trans KJ
  let Y:=c30rTod5FlatTailJetSize K
  let B:=33*(J+8*K+36*Y^4)^2
  let T:=max (max (max R Rf) (max Rg N.cutRadius)) (max (max Rs Rp) (max (max 1 (L^2)) (18*Y^4)))
  have TR:R≤T:=((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have B0:0≤B:=mul_nonneg (by norm_num) (sq_nonneg _)
  refine ⟨T,TR,B,B0,fun x hx=>?_⟩
  let r:=‖x‖
  have r1:1≤r:=R1.trans (TR.trans hx.le)
  have r0:0<r:=zero_lt_one.trans_le r1
  let W:=1+Real.log r
  have W1:1≤W:=by dsimp only [W];linarith only [Real.log_nonneg r1]
  have W0:0≤W:=zero_le_one.trans W1
  have threshold:max 1 (L^2)≤T:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Lr:W^2≤r:=(small r (threshold.trans hx.le)).2
  have atR:R<‖x‖:=TR.trans_lt hx
  have atf:Rf<‖x‖:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt ((le_max_left _ _).trans_lt hx)
  have atg:Rg<‖x‖:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt ((le_max_left _ _).trans_lt hx)
  have ats:Rs<‖x‖:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt ((le_max_right _ _).trans_lt hx)
  have atp:Rp<‖x‖:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt ((le_max_right _ _).trans_lt hx)
  have cut:N.cutRadius<‖x‖:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt ((le_max_left _ _).trans_lt hx)
  have X:restTimeWrittenSlice τ x∈N.V:=N.cutDomain x cut
  have sEq:σ=(fun y=>f y/((1+C.metric (Z y) 0 0)*Λ y)):=by
    funext y
    change (-C.metric (Z y) 0 0)/((1-(-C.metric (Z y) 0 0))*Λ y)=_
    rw [sub_neg_eq_add]
  let Block:(SpaceModel→ℝ)→Prop:=fun s=> 0<(1+C.metric (Z x) 0 0) ∧ 0<Λ x ∧ Λ x≤Gs*r ∧ DifferentiableAt ℝ Λ x ∧
    (1/8:ℝ)≤s x ∧
    s x≤Gs ∧
    DifferentiableAt ℝ s x ∧
    ∀i:Ix3,|normCutSpatialPartial Λ x i|≤Gs ∧
      |normCutSpatialPartial s x i|≤Gs*W^2/r^2 ∧
      DifferentiableAt ℝ (fun y=>θ y i) x ∧ |θ x i|≤Gs*W/r^2 ∧
      ∀j:Ix3,|normCutSpatialPartial (fun y=>θ y i) x j|≤Gs*W/r^3
  have Hraw:Block (fun y=>f y/((1+C.metric (Z y) 0 0)*Λ y)):=coeff x ats
  have sdata:Block σ:=(congrArg Block sEq.symm).mp Hraw
  obtain ⟨_,lamPos,lamBound,lamDiff,σp,σB,σd,rows⟩:=sdata
  have hV:=height x atR
  have hG:=floors x atp
  have gl:0<(γ x).det:=(by norm_num:(0:ℝ)<1/2).trans_le hG.2.2.1
  let O:=restActualExteriorOpen Rp
  have Oo:IsOpen O:=isOpen_lt continuous_const continuous_norm
  have near:∀ᶠy in 𝓝 x,y∈O:=Oo.mem_nhds atp
  have gs' :∀i j,DifferentiableAt ℝ (fun y=>γ y i j) x:=fun i j=>
    (((gs i j).1).contDiffAt (Oo.mem_nhds atp)).differentiableAt (by simp)
  have aD(i j:Ix3):DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x:=
    ((actualMatrix_inverse_coefficient_contDiffOn O γ (fun i j=>(gs i j).1)
      (fun y hy=>((by norm_num:(0:ℝ)<1/2).trans_le (floors y hy).2.2.1).ne') i j).contDiffAt
      (Oo.mem_nhds atp)).differentiableAt (by simp)
  have sy:∀ᶠy in 𝓝 x,(γ y).transpose=γ y:=near.mono (fun y hy=>(floors y hy).1)
  have invUnits:∀ᶠy in 𝓝 x,IsUnit (γ y).det:=near.mono
    (fun y hy=>isUnit_iff_ne_zero.mpr ((by norm_num:(0:ℝ)<1/2).trans_le (floors y hy).2.2.1).ne')
  have ineq:=c30rTod5_the_same_original_orbit_matrix_transfers_its_defect_and_first_derivatives_to_its_true_inverse_and_connection
    γ x (Gg*(W/r^2)) (Gg*(W/r^3)) (by positivity) (by positivity) invUnits gs' aD hG.2.2.2.2.1
    (fun i j=>by simpa only [γ,C,Z,Matrix.one_apply,restActualOrbitDelta] using (geom x atg i j).1)
    (fun i j k=>(geom x atg i j).2 k)
  have boundT:18*Y^4≤T:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have big:18*Y^4<r:=boundT.trans_lt hx
  have ff(i:Ix3):|graphDir (endUnitAxis i) v x|≤K*r^(-(3/2):ℝ):=by
    have a:=vf x atf i
    rw [show -(1/2:ℝ)-1= -(3/2) by ring] at a
    exact a.trans (mul_le_mul_of_nonneg_right Kf (Real.rpow_nonneg r0.le _))
  have hh(i j:Ix3):|graphCoreHessian v x i j|≤K*r^(-(5/2):ℝ):=
    (hV.2.1 i j).trans (mul_le_mul_of_nonneg_right KA (Real.rpow_nonneg r0.le _))
  have paid:C30RTod5HarmonicFlatPointPrices γ Λ σ v θ x K:=
    c30rTod5_the_true_abstract_optical_point_budget_produces_every_actual_flat_source_slot_without_ambient_unfolding
      γ Λ σ v θ x K Gs Gg K2 Gs0 Gg0 Ks Kg r1 Lr big hV.1 ff hh
      lamPos lamBound lamDiff σp σB σd rows aD hG.2.2.2.2.1 ineq.1 ineq.2.1 (fun i j=>ineq.2.2 i j i)
  have Y0:0≤Y:=mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans J1) _)
  have pay0:0≤36*Y^4:=mul_nonneg (by norm_num) (pow_nonneg Y0 _)
  have done:|graphCoreLaplacian v x|≤B*((1+Real.log r)^4*r^(-(7/2):ℝ)):=
    c30rTod5_the_actual_rest_time_written_slice_reads_the_same_harmonic_flat_source_directly
      C τ v Λ σ x X J K (36*Y^4) (zero_le_one.trans J1) K0 pay0 r1 2 gl gs' sy hV.2.2 σd
      paid.pressureDiff σp paid.pressureSmall aD paid.slopeDiff
      paid.raisedGradientDiff paid.raisedPhysicalShiftDiff paid.inverseRead paid.inverseDeriv
      paid.connection paid.hessian paid.slope paid.raisedGradient paid.raisedPhysicalShift
      paid.scalarDeriv paid.pressureDeriv
  exact done

#print axioms c30rTod5_the_same_original_raw_ADM_fields_and_the_given_physical_height_pay_their_flat_source
end
end EMClassification.Tod4
