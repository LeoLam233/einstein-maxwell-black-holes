import _native_ldh_flux_15.C30RSeatFluxActualTiltFromTheSameHarmonicGraph
import _native_ldh_flux_15.C30RSeatFluxActualNewtonHeightPaysTheTrueCartesianTiltJet
import _native_ldh_flux_15.C30RSeatFluxSameOriginalADMSuppliesTrueGraphCoefficientJets
import integration_tod3.SpinActualOuterMixedHeightLogBudget

/-! One actual final section, height clock and harmonic ADM chart supply
the two weak Cartesian tilt estimates used respectively by the outgoing
scalar flux and the Dirac seed. The remaining analytic data are the
original maximal graph height's preliminary two jets and its own flat
source; the slope, its derivative, and the coefficient rates are outputs. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic RestNewton SpinClifford SpinEnd SpinWeak StationaryTransform ChartCovariance Recovery SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    {Rmark:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D Rmark k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vlim S₀ R₀ A₀:ℝ) (Apos:0≤A₀) (n:ℕ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let v:=fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vlim
    let C:=D.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun y=>C.ernst ψ (restTimeWrittenSlice τ y)
    let L:=fun y=>Real.sqrt (-C.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq (actualWeakErnstU Er y))
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let V:=fun y=>(-(L y)⁻¹) • (fun i:Ix3=>met (κ (k.symm y)) (D.a⁻¹ • H.T (κ (k.symm y)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) y (endUnitAxis i)))
    ContMDiff CutModel STModel ∞ σ →
    ContDiffOn ℝ ∞ v {x:SpaceModel|S₀<‖x‖} →
    RestActualExteriorFirstJetRate v (1/2:ℝ) →
    (∀y:SpaceModel,R₀<‖y‖→
      |graphCoreLaplacian v y|≤A₀*((1+Real.log ‖y‖)^n*‖y‖^(-(7/2):ℝ)) ∧
      ∀i j:Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) y|≤A₀*‖y‖^(-(5/2:ℝ)+1/24)) →
    (∃c₀ R B:ℝ,1≤R ∧ 0≤B ∧ ∀y:SpaceModel,R<‖y‖→
      |v y-c₀*‖y‖⁻¹|≤B*‖y‖^(-(4/3:ℝ)) ∧
      ∀i:Ix3,|graphDir (endUnitAxis i) v y+c₀*‖y‖^(-3:ℝ)*y i|≤B*‖y‖^(-(7/3:ℝ))) ∧
    ∃Rv≥1,∃Bv≥0,∀y:SpaceModel,Rv<‖y‖→
      (∀i:Ix3,DifferentiableAt ℝ (fun z=>V z i) y) ∧
      (∀i:Ix3,|V y i|≤Bv*‖y‖^(-(2:ℝ)+1/24)) ∧
      (∀i j:Ix3,|actualGraphAxisDerivative j (fun z=>V z i) y|≤Bv*‖y‖^(-(5/2:ℝ)+1/24)) ∧
      ∀i:Ix3,|V y i|≤Bv*‖D.sameADMMass⁻¹ • y‖^(-(2:ℝ)+1/24):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ v C ψ Er L met V ss vs vJ data
  let f:=fun y=> -(C.metric (restTimeWrittenSlice τ y) 0 0)
  let q:=fun y=>1+C.metric (restTimeWrittenSlice τ y) 0 0
  let θ:=fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y)
  let b:=fun y=>f y/(q y*L y)
  let Q:=max D.cutRadius D.productRadius
  obtain ⟨Rc,Rc1,B,B1,coeff⟩:=
    the_same_original_ADM_Ernst_and_physical_shift_supply_the_actual_graph_coefficients_in_every_raw_cartesian_direction H τ D mp
  let R:=1+max S₀ (max Rc (max R₀ (max Q Rmark)))
  have Sc:S₀<R:=(le_max_left _ _).trans_lt (by unfold R;linarith)
  have Pr:Rc<R:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt (by unfold R;linarith)
  have DPr:R₀<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (by unfold R;linarith)
  have QR:Q<R:=((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt
    (by unfold R;linarith)
  have mr:Rmark<R:=((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt
    (by unfold R;linarith)
  have R1:1≤R:=Rc1.trans Pr.le
  have two:R≤2*R:=by linarith only [R1]
  have B0:0≤B:=zero_le_one.trans B1
  obtain ⟨W,Wp,logθ⟩:=actual_outer_log_power_bounded_by_any_small_power 1 (1/24:ℝ) (by norm_num)
  obtain ⟨J,Jp,logb⟩:=actual_outer_log_power_bounded_by_any_small_power 2 (3/2:ℝ) (by norm_num)
  let A:=A₀+B+B*W+B*J
  have ap:0≤A:=by unfold A;positivity
  have leA:A₀≤A:=by unfold A; linarith only [B0,mul_nonneg B0 Wp.le,mul_nonneg B0 Jp.le]
  have leB:B≤A:=by unfold A; linarith only [Apos,mul_nonneg B0 Wp.le,mul_nonneg B0 Jp.le]
  have leW:B*W≤A:=by unfold A; linarith only [Apos,B0,mul_nonneg B0 Jp.le]
  have leJ:B*J≤A:=by unfold A; linarith only [Apos,B0,mul_nonneg B0 Wp.le]
  have mulPrice(y:SpaceModel)(hy:2*R<‖y‖) (i:Ix3):
      V y i=b y*(graphDir (endUnitAxis i) v y+θ y i):=by
    have far:=two.trans_lt hy
    have site:y∈k.target:=by rw [mark.1]; exact mr.trans far
    have raw:=coeff y (Pr.trans far)
    have exactV:=(the_true_final_optical_tilt_is_the_derivative_of_its_own_original_harmonic_height_plus_the_physical_shift
      H D σ sec mark cut Q vlim (le_max_left _ _) (le_max_right _ _) ss).2 y site (QR.trans far) raw.1.ne' raw.2.1
    exact congrFun exactV.2.2 i
  have own(y:SpaceModel)(hy:2*R<‖y‖):
      DifferentiableAt ℝ b y ∧ |b y|≤A ∧
      (∀ j,|actualGraphAxisDerivative j b y|≤A*‖y‖^(-(1/2):ℝ)) ∧
      ∀i,DifferentiableAt ℝ (fun z=>θ z i) y ∧ |θ y i|≤A*‖y‖^(-(2:ℝ)+1/24) ∧
      ∀j,|actualGraphAxisDerivative j (fun z=>θ z i) y|≤A*‖y‖^(-(3:ℝ)+1/24):=by
    let r:=‖y‖
    let w:=1+Real.log r
    have rr:1≤r:=R1.trans (two.trans hy.le)
    have r0:0<r:=zero_lt_one.trans_le rr
    obtain ⟨_,_,_,_,bl,bh,bd,rows⟩:=coeff y (Pr.trans (two.trans_lt hy))
    have bpos:0<b y:=(by norm_num:(0:ℝ)<1/8).trans_le bl
    have tame (m:ℕ) (z a C : ℝ)
        (budget:|z|≤B*w^m/r^2)
        (log: w^m≤C*r^a) :
        |z|≤(B*C)*r^(a-2):=by
      refine budget.trans ?_
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log B0) (sq_nonneg r)).trans_eq ?_
      rw [←mul_assoc,mul_div_assoc,←Real.rpow_ofNat,←Real.rpow_sub r0]
    have bv:|b y|≤A:=by rw [abs_of_pos bpos]; exact bh.trans leB
    refine ⟨bd,bv,?_,?_⟩
    · intro j
      have h:=tame 2 (normCutSpatialPartial b y j) (3/2) J ((rows j).2.1) (logb r rr)
      rw [show (3/2:ℝ)-2= -(1/2) by norm_num] at h
      exact h.trans (mul_le_mul_of_nonneg_right leJ (Real.rpow_nonneg r0.le _))
    · intro i
      obtain ⟨_,_,id,iv,ij⟩:=rows i
      have Wv:w≤W*r^(1/24:ℝ):=by simpa only [pow_one] using logθ r rr
      refine ⟨id,?_,?_⟩
      · have h:=tame 1 (θ y i) (1/24) W (by simpa only [pow_one] using iv)
          (by simpa only [pow_one] using Wv)
        rw [show (1/24:ℝ)-2= -(2:ℝ)+1/24 by ring] at h
        exact h.trans (mul_le_mul_of_nonneg_right leW (Real.rpow_nonneg r0.le _))
      · intro j
        refine (ij j).trans ?_
        calc
          _≤B*(W*r^(1/24:ℝ))/r^3:=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Wv B0) (pow_nonneg r0.le 3)
          _=(B*W)*r^(-(3:ℝ)+1/24):=by
            rw [←mul_assoc,mul_div_assoc,←Real.rpow_natCast,←Real.rpow_sub r0]
            congr 2
            ring
          _≤_:=mul_le_mul_of_nonneg_right leW (Real.rpow_nonneg r0.le _)
  obtain ⟨newton,Rv,Rv1,Bv,Bv0,Tail⟩:=
    actual_the_same_original_harmonic_height_and_its_true_Newton_term_pay_the_final_cartesian_tilt_and_its_preliminary_derivative
      v b θ V S₀ R A₀ A R1 Sc Apos ap n vs vJ
      (fun y hy=>(data y (DPr.trans (two.trans_lt hy))).1) mulPrice own
      (fun y hy i j=>((data y (DPr.trans (two.trans_lt hy))).2 i j).trans
        (mul_le_mul_of_nonneg_right leA (Real.rpow_nonneg (norm_nonneg y) _)))
  let μ:=D.sameADMMass
  let Jv:=max Bv (Bv*μ^(-(2:ℝ)+1/24))
  refine ⟨?_,Rv,Rv1,Jv,Bv0.trans (le_max_left _ _),?_⟩
  · obtain ⟨C,C0,h⟩:=newton
    refine ⟨actualRestCriticalCoefficient (restOuterFilledTail R v),2*R,C,?_,C0,h⟩
    linarith only [R1]
  · intro y hy
    obtain ⟨vd,vv,vt⟩:=Tail y hy
    refine ⟨vd,fun i=>(vv i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg y) _)),
      fun i j=>(vt i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg y) _)),?_⟩
    intro i
    have r:‖y‖=μ*‖μ⁻¹ • y‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),←mul_assoc,mul_inv_cancel₀ mp.ne',one_mul]
    have w:=vv i
    conv at w => rhs; rw [r,Real.mul_rpow mp.le (norm_nonneg _),←mul_assoc]
    exact w.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

#print axioms the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
end
end EMClassification.Tod3.C30RSeatFlux
