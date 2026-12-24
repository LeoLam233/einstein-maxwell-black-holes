import C30RTod5TheActualHarmonicOldMetricCarriesItsOneUniformFarThresholdAndAllTrueCartesianCutoffPricesForEveryLatePhysicalRadiusR3
import C30RTod5TheLiteralHarmonicStationaryTubeHasItsOwnInvertibleOriginalReadAndBothPhysicalClockCovectorsR5
import C30RTod5TheSameOriginalNormalizedOrbitClockReadsItsRealInverseSquareInEveryTrueFourDimensionalEndWriterR4
import C30RSeatSpin.OriginalPhysicalTheAlreadySelectedADMHarmonicChartHasItsExactFullOuterLogSphereAndTheSameZeroTimeInverseR2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

private theorem tod5_same_stationary_flat_limit_has_its_true_inverse_00
    (B:Matrix Ix4 Ix4 ℝ)(Bd:B.det<0)(η:ℝ)(hp:0<η):
    ∃ε>0,∀G:Matrix Ix4 Ix4 ℝ,dist G B<ε→
      G.det<0 ∧ |(G⁻¹) 0 0-(B⁻¹) 0 0|<η:=by
  let O:Set (Matrix Ix4 Ix4 ℝ):={x|x.det<0}
  have op:IsOpen O:=isOpen_Iio.preimage (by fun_prop : Continuous (fun x:Matrix Ix4 Ix4 ℝ=>x.det))
  let p(i j:Ix4):Matrix Ix4 Ix4 ℝ→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj j:(Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
  have sm(i j:Ix4):ContDiffOn ℝ ∞ (fun x:Matrix Ix4 Ix4 ℝ=>x i j) O:=(p i j).contDiff.contDiffOn
  have cv:ContinuousAt (fun x:Matrix Ix4 Ix4 ℝ=>(x⁻¹) 0 0) B:=
    ((actualMatrix_inverse_coefficient_contDiffOn O (fun x:Matrix Ix4 Ix4 ℝ=>x) sm
      (fun x hx=>(show x.det<0 from hx).ne) 0 0).continuousOn).continuousAt (op.mem_nhds Bd)
  have lim : ∀ᶠ G in 𝓝 B, |(G⁻¹) 0 0-(B⁻¹) 0 0|<η:=
    (cv.eventually (Metric.ball_mem_nhds ((B⁻¹) 0 0) hp)).mono (fun G h=>by
      simpa only [Metric.mem_ball,Real.dist_eq] using h)
  obtain ⟨ε,ep,small⟩:=Metric.mem_nhds_iff.mp ((op.eventually_mem Bd).and lim)
  exact ⟨ε,ep,fun G g=>small g⟩

set_option maxHeartbeats 0 in
/-- On the actual inherited harmonic Cartesian end the lapse scale is
the original unit ADM scale. The unchanged Killing norm and the inverse
of the matched time both approach their own Minkowski entries, uniformly
on the whole original logarithmic sphere. -/
theorem c30rTod5_the_same_true_unit_harmonic_end_supplies_both_original_outer_scalar_prices_on_each_whole_logarithmic_sphere
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(unit:N.a=1)
    (k:OpenPartialHomeomorph Q V)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (b:ℝ)(bp:0<b)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (rad:∀q∈e.source,(e q).1=Real.log ‖k q‖ ∧ (e q).2.val=‖k q‖⁻¹ • k q)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (tr:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)):
    ∀η>0,∃d:ℝ,∀s≥d,∀y:ActualEndUnitSphere,
      let q:=e.symm (s,y)
      1-η≤c30rOriginalF H (N.product (0,q)).val ∧
      c30rTod5OriginalTrueOrbitInverseClock N q≤ -1+η:=by
  classical
  letI:=H.actualOrbitChartedSpace
  intro η hp
  obtain ⟨et,back⟩:=the_already_selected_harmonic_ADM_log_chart_has_exactly_its_full_logarithmic_sphere_and_its_own_literal_physical_zero_time_inverse
    N k e b bp AF rad
  obtain ⟨R,Rb,RP,RD,kt,ks,kS,kI,cut⟩:=AF
  obtain ⟨A,B,B₂,Ac,ap,cp,far⟩:=
    c30rTod5_the_original_unnormalized_clock_has_both_flat_cartesian_price_and_fast_covariant_mixed_row_on_its_own_harmonic_tail
      N R RD RP k kt cut kI
  let M₀:=c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ)
  let X:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
  obtain ⟨md,_,minv,_,_,_⟩:=
    c30rTod5_the_outer_original_flat_reference_has_its_exact_inverse_spatial_slots_and_native_lorentz_structure N.a N.a0
  have nd:M₀.det<0:=md
  obtain ⟨ε,ep,inv⟩:=tod5_same_stationary_flat_limit_has_its_true_inverse_00 M₀ nd η hp
  let d₀:=min ε η
  have dp:0<d₀:=lt_min ep hp
  let S:=max b (max A (B/d₀))+1
  have Sb:b<S:= (le_max_left _ _).trans_lt (lt_add_one _)
  have SA:A<S:=((le_max_left A _).trans (le_max_right b _)).trans_lt (lt_add_one _)
  have SD:B/d₀<S:=((le_max_right A _).trans (le_max_right b _)).trans_lt (lt_add_one _)
  have Sp:0<S:=bp.trans Sb
  refine ⟨Real.log S,?_⟩
  intro s sd y q
  let x:=Real.exp s • y.val
  have yn:‖y.val‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using y.property
  have nx:‖x‖=Real.exp s:=by rw [show x=Real.exp s•y.val from rfl,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,yn,mul_one]
  have sx:S≤‖x‖:=by rw [nx,←Real.exp_log Sp];exact Real.exp_le_exp.mpr sd
  have bs:Real.log b<s:=((Real.log_lt_log bp Sb).trans_le sd)
  have zs:(s,y)∈e.target:=by rw [et];exact ⟨bs,mem_univ _⟩
  have qX:q=k.symm x:=(back (s,y) zs).1
  have xp:0<‖x‖:=Sp.trans_le sx
  have Ax:A<‖x‖:=SA.trans_le sx
  have kx:x∈k.target:=by rw [kt];exact Rb.trans (Sb.trans_le sx)
  let z:=restTimeWrittenSlice 0 x
  let G:=restMassActualNativeSpacetimeTensorPull X H.g z
  have rates:∀i j,|G i j-M₀ i j|≤B/‖x‖:=(far x Ax 0).2.1
  have near:B/‖x‖<d₀:=by
    have h:= (div_lt_iff₀ dp).mp (SD.trans_le sx)
    exact (div_lt_iff₀ xp).mpr (by rwa [mul_comm] at h)
  have gnorm:dist G M₀<ε:=by
    rw [dist_eq_norm]
    exact ((Matrix.norm_le_iff (div_nonneg ap xp.le)).mpr rates).trans_lt (near.trans_le (min_le_left _ _))
  obtain ⟨gd,ib⟩:=inv G gnorm
  have Z:X z=(N.product (0,q)).val:=by
    change (N.product ((1:ℝ)*z 0,k.symm (restActualGraphProjection z))).val=_
    rw [qX,rest_actual_graph_projection_slice,(rest_time_written_slice_reads 0 x 0).1,mul_zero]
  have tlin(t:ℝ)(p:Q):T (N.product (t,p)).val=t:=
    (congrArg Prod.fst (tr (N.product (t,p)))).symm.trans (congrArg Prod.fst (N.product.symm_apply_apply (t,p)))
  have tS:ContMDiffAt STModel RModel ∞ T (X z):=by rw [Z];exact Ts.contMDiffAt (H.actualOutside_isOpen.mem_nhds (N.product (0,q)).property)
  have bT:=c30rTod5_the_original_matched_clock_inverse_is_the_full_dual_square_of_that_same_clock_in_each_actual_end_writer
    N Qe T tlin q 0 X z Z tS (isUnit_iff_ne_zero.mpr gd.ne)
  have TX:T∘X=fun w:E=>axisRead 0 w:=by
    funext w
    change T (N.product ((1:ℝ)*w 0,k.symm (restActualGraphProjection w))).val=axisRead 0 w
    rw [tlin,one_mul]
    rfl
  have row:(fun j=>chartPartial (T∘X) z j)=stationTime:=by
    rw [TX]
    funext j
    change fderiv ℝ (fun w:E=>axisRead 0 w) z (eAxis j)=_
    rw [(axisRead 0).hasFDerivAt.fderiv]
    simp [axisRead,eAxis,stationTime,eq_comm]
  have sq₀:c30rTod5ActualClockDualSquare G stationTime=(G⁻¹) 0 0:=by
    unfold c30rTod5ActualClockDualSquare frameTwoEval
    simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,
      zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
  have exact_b:c30rTod5OriginalTrueOrbitInverseClock N q=(G⁻¹) 0 0:=by
    rw [bT.2,row]
    exact sq₀
  have model_b:(M₀⁻¹) 0 0= -1:=by
    change ((c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ) : Matrix Ix4 Ix4 ℝ)⁻¹) 0 0=_
    rw [minv,unit]
    norm_num
  have sz:restActualGraphProjection z∈k.target:=by rwa [rest_actual_graph_projection_slice]
  have nx':restActualGraphProjection z≠0:=by
    rw [rest_actual_graph_projection_slice]
    exact norm_ne_zero_iff.mp xp.ne'
  have time:=c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors N k z sz nx' kS kI
  have sameX:(fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val)=X:=by simp only [unit,inv_one,X]
  have e₀:actualAxisRepack.symm ((1:ℝ),(0:V))=eAxis 0:=by rw [←actual_axisRepack_axis0,ContinuousLinearEquiv.symm_apply_apply]
  have leg:mfderiv STModel STModel X z (eAxis 0)=H.T (X z):=by
    let Y:=fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val
    have h : mfderiv STModel STModel Y z (actualAxisRepack.symm ((1:ℝ),(0:V))) =
        N.a⁻¹ • H.T (Y z) := time.2.2.2.2.2.2
    have Yeq:Y=X:=sameX
    rw [Yeq,e₀,unit,inv_one,one_smul] at h
    exact h
  have ff:G 0 0= -c30rOriginalF H (N.product (0,q)).val:=by
    change H.g (X z) (mfderiv STModel STModel X z (eAxis 0)) (mfderiv STModel STModel X z (eAxis 0))=_
    rw [leg,Z,c30rOriginalF,neg_neg]
  have m₀:M₀ 0 0= -1:=by
    simp [M₀,c30rTod5ActualTimeSpatialBlock,unit]
  have g₀:|G 0 0-M₀ 0 0|<η:=(rates 0 0).trans_lt (near.trans_le (min_le_right _ _))
  rw [ff,m₀] at g₀
  rw [model_b] at ib
  rw [exact_b]
  exact ⟨by linarith only [(abs_lt.mp g₀).2],by linarith only [(abs_lt.mp ib).2]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_unit_harmonic_end_supplies_both_original_outer_scalar_prices_on_each_whole_logarithmic_sphere
