import C30RTod5TheSamePhysicalSharpOuterMatrixPaysItsNormalizedCartesianComparisonPricesAtEveryActualFarCenterOnTheWholePositiveBandR4
import C30RTod5TheTrueCanonicalCartesianSpatialBlockSuppliesTheActualLorentzFrameUnderExactlyItsUniformFlatToleranceR4
import C30RTod5TheSameSixteenPhysicalScalarJetPricesGiveFullCartesianMatrixDerivativeAndItsLipschitzRateR3
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => (Ix4→Ix4→ℝ)

private theorem actualHarmonicTrueAxisJetOrders (f:V→ℝ)(y:V)(fs:ContDiffAt ℝ ∞ f y) :
    (∀ k:Ix3,|graphDir (endUnitAxis k) f y|≤‖iteratedFDeriv ℝ 1 f y‖) ∧
    ∀ k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) y|≤
      ‖iteratedFDeriv ℝ 2 f y‖ := by
  have ax (k:Ix3) : ‖endUnitAxis k‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one _
  constructor
  · intro k
    rw [norm_iteratedFDeriv_one]
    change |fderiv ℝ f y (endUnitAxis k)|≤‖fderiv ℝ f y‖
    simpa only [Real.norm_eq_abs,ax k,mul_one] using (fderiv ℝ f y).le_opNorm (endUnitAxis k)
  · intro k l
    let T:(V→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)
    have fd:DifferentiableAt ℝ (fderiv ℝ f) y:=
      (fs.fderiv_right (m:=1) (by simp)).differentiableAt (by norm_num)
    let v:Fin 2→V:=![endUnitAxis l,endUnitAxis k]
    have v₀:v 0=endUnitAxis l:=rfl
    have v₁:v 1=endUnitAxis k:=rfl
    have h:= (iteratedFDeriv ℝ 2 f y).le_opNorm v
    rw [Fin.prod_univ_two,v₀,v₁,ax l,ax k,one_mul,mul_one] at h
    rw [iteratedFDeriv_two_apply,v₀,v₁,Real.norm_eq_abs] at h
    change |fderiv ℝ (T∘fderiv ℝ f) y (endUnitAxis l)|≤_
    rw [fderiv_comp y T.differentiableAt fd,T.fderiv]
    exact h

set_option maxHeartbeats 0 in
/-- The same normalized physical AF coefficient map satisfies the full
operator-norm estimates required by the stationary Cartesian equation.
The near-flat comparison also produces the actual Lorentz frame at
every spatial point of its open box and at every written time. -/
theorem c30rTod5_the_true_canonically_normalized_sharp_outer_matrix_has_full_Ctwo_linear_rates_and_its_original_open_lorentz_cartesian_room
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace E M][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) V)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(ρ:ℝ)(ρp:0<ρ):
    let X:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let raw:=fun (s:ℝ)(y:V)=>restMassActualNativeSpacetimeTensorPull X
      (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let u:=fun (s:ℝ)(i:Ix4)=>c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
    let U:=ball (0:V) 64
    ∃R≥1,∃D≥0,∀q:V,R<‖q‖→∀s∈Icc δ (1:ℝ),
      let B₀:V→Mat:=fun y i j=>u s i*u s j*raw s (actualGraphOuterDilation q (‖q‖/128) y) i j
      let G:Cov2:=fun z=>B₀ (actualAxisRepack z).2
      ContDiffOn ℝ ∞ B₀ U ∧
      (∀x∈U,(show Matrix Ix4 Ix4 ℝ from B₀ x).transpose=B₀ x ∧ ‖B₀ x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ ∧
        ‖fderiv ℝ B₀ x‖≤D/‖q‖) ∧
      (∀x∈U,∀y∈U,‖B₀ x-B₀ y‖≤(D/‖q‖)*‖x-y‖ ∧
        ‖fderiv ℝ B₀ x-fderiv ℝ B₀ y‖≤(D/‖q‖)*‖x-y‖) ∧
      ∀z:E,(actualAxisRepack z).2∈U→
        (G z).det<0 ∧ chartB G z (eAxis 0) (eAxis 0)<0 ∧
        ∃J:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (J v) (J w):=by
  intro X raw u U
  have detC:Continuous (fun B:Mat=>(show Matrix Ix4 Ix4 ℝ from B).det):=
    by
      simp only [Matrix.det_apply]
      fun_prop
  have detO:IsOpen {B:Mat|(show Matrix Ix4 Ix4 ℝ from B).det<0}:=isOpen_lt detC continuous_const
  let flatM:Mat:=fun i j=>originalRestFlatMetric i j
  have flatIn:flatM∈{B:Mat|(show Matrix Ix4 Ix4 ℝ from B).det<0}:=by
    change originalRestFlatMetric.det<0
    rw [originalRestFlatMetric_det]
    norm_num
  obtain ⟨a,ap,ar⟩:=Metric.isOpen_iff.mp detO flatM flatIn
  let η:=min (1/18:ℝ) (min ρ (a/2))
  have ηp:0<η:=lt_min (by norm_num) (lt_min ρp (half_pos ap))
  have η₁:η≤1/18:=min_le_left _ _
  have ηρ:η≤ρ:=(min_le_right _ _).trans (min_le_left _ _)
  have ηa:η≤a/2:=(min_le_right _ _).trans (min_le_right _ _)
  let f (n:ℕ) (hp:0<n):=
    c30rTod5_each_fixed_positive_parameter_band_has_one_real_normalized_cartesian_far_room_with_uniform_small_actual_spatial_derivatives
      N Qe unit qa qb qψ k eAF B AF δ dp d1 η ηp n hp
  obtain ⟨R₁,R₁1,A₁,A₁0,S₁⟩:=f 1 (by decide)
  obtain ⟨R₂,_,A₂,A₂0,S₂⟩:=f 2 (by decide)
  let D:=9*(A₁+A₂)
  refine ⟨max R₁ R₂,R₁1.trans (le_max_left _ _),D,by positivity,?_⟩
  intro q late s hs B₀ G
  have g1:=S₁ q ((le_max_left _ _).trans_lt late) s hs
  have g2:=S₂ q ((le_max_right _ _).trans_lt late) s hs
  have qp:0<‖q‖:=zero_lt_one.trans (R₁1.trans_lt ((le_max_left _ _).trans_lt late))
  have af(i j:Ix4):c30rTod5ActualTimeSpatialBlock (-1) (1:Matrix Ix3 Ix3 ℝ) i j=originalRestFlatMetric i j:=by
    have a₁(i:Ix3):(![1,1,1]:Ix3→ℝ) i=1:=by fin_cases i <;> rfl
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,Matrix.one_apply,Matrix.diagonal_apply,
        Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),a₁]
  have close(x:V)(Xx:x∈U)(i j:Ix4):|B₀ x i j-originalRestFlatMetric i j|≤η:=by
    rw [←af i j]
    exact (g1.2 x Xx i j).1.le
  have flat(x:V)(Xx:x∈U):‖B₀ x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤η:=by
    change ‖(fun i j:Ix4=>B₀ x i j-originalRestFlatMetric i j)‖≤η
    apply (pi_norm_le_iff_of_nonneg ηp.le).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg ηp.le).mpr
    intro j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using close x Xx i j
  have sy(x:V)(_ : x∈U):(show Matrix Ix4 Ix4 ℝ from B₀ x).transpose=B₀ x:=by
    ext i j
    let z:=restTimeWrittenSlice 0 (actualGraphOuterDilation q (‖q‖/128) x)
    let v:=fun t:Ix4=>mfderiv STModel STModel X z (eAxis t)
    change u s j*u s i*c30rGlobalSharpTensor Qe s (X z) (v j) (v i) =
      u s i*u s j*c30rGlobalSharpTensor Qe s (X z) (v i) (v j)
    rw [c30rGlobalSharpEval,c30rGlobalSharpEval,actualMetric_symmetry H.g H.lorentz _ (v j) (v i)]
    ring
  have jet(x:V)(Xx:x∈U)(i j:Ix4):=
    actualHarmonicTrueAxisJetOrders (fun y:V=>B₀ y i j) x ((g1.1 i j).contDiffAt (isOpen_ball.mem_nhds Xx))
  obtain ⟨BS,bd,bdL,bd₂⟩:=
    c30rTod5_the_original_full_matrix_jet_pays_both_uniform_operator_norms_and_true_lipschitz_prices_from_its_own_scalar_slots
      B₀ U isOpen_ball (convex_ball _ _) g1.1 (A₁/‖q‖) (A₂/‖q‖)
      (div_nonneg A₁0 qp.le) (div_nonneg A₂0 qp.le)
      (fun x Xx i j k=>(jet x Xx i j).1 k |>.trans ((g1.2 x Xx i j).2))
      (fun x Xx i j k l=>(jet x Xx i j).2 k l |>.trans ((g2.2 x Xx i j).2))
  have f₁:3*(A₁/‖q‖)≤D/‖q‖:=by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by dsimp [D];linarith only [A₁0,A₂0]) qp.le
  have f₂:9*(A₂/‖q‖)≤D/‖q‖:=by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by dsimp [D];linarith only [A₁0,A₂0]) qp.le
  refine ⟨BS,fun x Xx=>⟨sy x Xx,(flat x Xx).trans ηρ,(bd x Xx).trans f₁⟩,
    fun x Xx y Y=>⟨(bdL x Xx y Y).trans (mul_le_mul_of_nonneg_right f₁ (norm_nonneg _)),
      (bd₂ x Xx y Y).trans (mul_le_mul_of_nonneg_right f₂ (norm_nonneg _))⟩,?_⟩
  intro z Z
  let y:V:=(actualAxisRepack z).2
  have Y:y∈U:=Z
  have distFlat:dist (B₀ y) flatM<a:=by
    rw [dist_eq_norm]
    exact ((flat y Y).trans ηa).trans_lt (half_lt_self ap)
  have de:(show Matrix Ix4 Ix4 ℝ from B₀ y).det<0:=ar (Metric.mem_ball.mpr distFlat)
  have tm:chartB G z (eAxis 0) (eAxis 0)<0:=by
    have eq:chartB G z (eAxis 0) (eAxis 0)=B₀ y 0 0:=(chartB_axes G z 0 0).trans (show G z 0 0=B₀ y 0 0 from rfl)
    have o:originalRestFlatMetric 0 0= -1:=rfl
    have hh:=close y Y 0 0
    rw [o] at hh
    linarith only [eq,(le_abs_self _).trans hh,η₁]
  have sp(i j:Ix3):|B₀ y i.succ j.succ-1*(1:Matrix Ix3 Ix3 ℝ) i j|≤1/18:=by
    have eq:originalRestFlatMetric i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j:=by
      fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply,Matrix.one_apply]
    rw [one_mul,←eq]
    exact (close y Y i.succ j.succ).trans η₁
  obtain ⟨_,J,jr⟩:=c30rTod5_positive_cartesian_spatial_slots_at_their_true_flat_scale_pay_all_lorentz_legs_before_any_maximal_graph
    (B₀ y) 1 zero_lt_one (sy y Y) de (by simpa only [one_div] using sp)
  refine ⟨de,tm,J,?_⟩
  intro v w
  have pair:chartB G z v w=actualFillingPair4 (B₀ y) w v:=by
    rw [chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show G z i j=B₀ y i j from rfl]
    ring
  rw [pair,jr]
  simp only [graphMinkowskiPair]
  exact congrArg₂ (· + ·) (congrArg Neg.neg (mul_comm _ _))
    (Finset.sum_congr rfl (fun _ _=>mul_comm _ _))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_canonically_normalized_sharp_outer_matrix_has_full_Ctwo_linear_rates_and_its_original_open_lorentz_cartesian_room
