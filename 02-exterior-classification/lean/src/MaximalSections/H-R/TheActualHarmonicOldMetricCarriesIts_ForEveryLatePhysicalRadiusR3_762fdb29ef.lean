import C30RTod5TheTrueOldHarmonicCartesianTensorAndItsOneNonlinearFlatCutoffAreSmoothThroughoutTheExactCommonBuffer
import C30RTod5TheSameUnnormalizedOriginalClockHasTheActualInverseShiftInputFromItsOwnFasterCovariantHarmonicMixedRowR4
import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3

import C30RTod5OneOldHarmonicOuterReferencePaysAllUniformActualCutoffAndInverseShiftPricesUsingOnlyTheSameOriginalCovariantRatesR4
import C30RTod5EveryTrueBufferedHarmonicCartesianEventOfOneOldDoubleHasOneIdenticalInstalledMetricAcrossTheThreePhysicalRegionsOnBothPagesR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}


variable {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The original four dimensional harmonic writer gives both
actual switch endpoint identities, genuine smoothness and all
uniform inverse prices on one and the same far chart. The threshold
and constants are fixed before choosing a new physical cut. -/
theorem c30rTod5_the_same_original_harmonic_cartesian_metric_pays_all_uniform_weak_comparison_slots_and_its_actual_two_nonlinear_cutoff_endpoints
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B):
    let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G₀:=fun y:SpaceModel=>restMassActualNativeSpacetimeTensorPull V H.g (restTimeWrittenSlice 0 y)
    let M:=c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ)
    let G:=fun (ε:ℝ)(y:SpaceModel)=>c30rTod5GenuineNativeTemporalCutoff (G₀ y) M
      (Real.smoothTransition ((‖y‖-ε)/ε))
    ∃(S m₀ Mt ma A K:ℝ),1≤S ∧ B≤S ∧ 0<m₀ ∧ 0≤Mt ∧ 0<ma ∧ 0<A ∧ 0≤K ∧
    ∀ε>0,
      (∀i j,ContDiffOn ℝ ∞ (fun y=>G ε y i j) {y|S<‖y‖}) ∧
      ∀y:SpaceModel,S<‖y‖→
      let h:=G ε y
      h.det<0 ∧ h.transpose=h ∧
      (‖y‖≤ε→h=G₀ y) ∧ (2*ε≤‖y‖→h=M) ∧
      (h⁻¹).transpose=h⁻¹ ∧
      m₀≤Real.sqrt (-h.det) ∧ Real.sqrt (-h.det)≤Mt ∧
      0< -(h⁻¹) 0 0 ∧ -(h⁻¹) 0 0≤A ∧ ma≤Real.sqrt (-(h⁻¹) 0 0) ∧
      (∀i:Ix3,|(h⁻¹) i.succ 0|≤K*actualOuterGraphShiftL2Majorant y) ∧
      ∀p:SpaceModel,
        |-(∑i:Ix3,(h⁻¹) i.succ 0*p i)|≤3*‖p‖ ∧
        (1/2:ℝ)*‖p‖^2≤∑i:Ix3,∑j:Ix3,(h⁻¹) i.succ j.succ*p i*p j:=by
  intro V G₀ M G
  letI:=H.actualOrbitChartedSpace
  obtain ⟨R,BR,RP,RD,KT,SUB,KS,KI,CUT⟩:=AF
  obtain ⟨S₀,D₁,D₂,HR,D₁p,D₂p,near⟩:=
    c30rTod5_the_original_unnormalized_clock_has_both_flat_cartesian_price_and_fast_covariant_mixed_row_on_its_own_harmonic_tail N R RD RP k KT CUT KI
  obtain ⟨δ,δp,K,Kp,mP,Mp,maP,AP,test⟩:=
    c30rTod5_the_actual_harmonic_far_threshold_pays_all_cutoff_prices_and_fast_inverse_row_uniquely_from_its_same_original_covariant_matrix
      N.a D₂ N.a0 D₂p
  obtain ⟨detM,_,invM,_,_,_,_⟩:=
    c30rTod5_the_outer_original_flat_reference_has_its_exact_inverse_spatial_slots_and_native_lorentz_structure N.a N.a0
  have tM:(M⁻¹) 0 0<0:=by
    change ((c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ))⁻¹) 0 0<0
    rw [invM]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos N.a0)
  let S:=max S₀ (max B (D₁/δ))
  have S₁:1≤S:=(le_max_right R 1).trans (HR.trans (le_max_left _ _))
  have hS:∀y:SpaceModel,S<‖y‖→0<‖y‖:=fun y hy=>(zero_lt_one.trans_le S₁).trans hy
  have distance(y:SpaceModel)(hy:S<‖y‖):dist (G₀ y) M<δ:=by
    have p:=near y ((le_max_left _ _).trans_lt hy) 0
    rw [dist_eq_norm]
    have N:‖G₀ y-M‖≤D₁/‖y‖:=(Matrix.norm_le_iff (div_nonneg D₁p (hS y hy).le)).mpr (fun i j=>p.2.1 i j)
    exact N.trans_lt ((div_lt_iff₀ (hS y hy)).mpr (by
      have ha: D₁/δ<‖y‖:=((le_max_right B _).trans (le_max_right S₀ _)).trans_lt hy
      have h: D₁<‖y‖*δ:=(div_lt_iff₀ δp).mp ha
      rwa [mul_comm] at h))
  let m₀:=Real.sqrt (-M.det/2)
  let Mt:=Real.sqrt (1-M.det)
  let ma:=Real.sqrt (-(M⁻¹) 0 0/2)
  let A:=1-(M⁻¹) 0 0
  refine ⟨S,m₀,Mt,ma,A,K,S₁,?_,mP,Mp,maP,AP,Kp,?_⟩
  · exact (le_max_left B _).trans (le_max_right S₀ _)
  intro ε ep
  let χ:=fun y:SpaceModel=>Real.smoothTransition ((‖y‖-ε)/ε)
  have data(y:SpaceModel)(hy:S<‖y‖):=
    test (G₀ y) (χ y) (actualOuterGraphShiftL2Majorant y) (distance y hy)
      (near y ((le_max_left _ _).trans_lt hy) 0).1
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      (by rw [actualOuterGraphShiftL2Majorant,indicator_of_mem (show y∈{z:SpaceModel|1<‖z‖} from S₁.trans_lt hy)];
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.log_nonneg (S₁.trans hy.le)))
      (near y ((le_max_left _ _).trans_lt hy) 0).2.2
  have sm:= (c30rTod5_the_old_harmonic_cutoff_tensor_is_smooth_as_one_literal_cartesian_field_on_its_own_true_outer_domain
    N R RD RP k KT CUT KI).2
  refine ⟨sm ε {y|S<‖y‖} (fun y hy=>KT.symm ▸ ((le_max_left R 1).trans (HR.trans (le_max_left _ _)) |>.trans_lt hy))
    hS (fun y hy=>⟨(data y hy).1.ne,(data y hy).2.1⟩) detM.ne tM,?_⟩
  intro y hy h
  obtain ⟨_,_,zero,one,neg,sym,isym,l,u,t,tt,tr,mix,quad⟩:=data y hy
  have z₀(hy:‖y‖≤ε):χ y=0:=Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) ep.le)
  have z₁(hy:2*ε≤‖y‖):χ y=1:=Real.smoothTransition.one_of_one_le ((le_div_iff₀ ep).mpr (by linarith))
  exact ⟨neg,sym,fun hy=>zero (z₀ hy),fun hy=>one (z₁ hy),isym,l,u,t,tt,tr,mix,quad⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_harmonic_cartesian_metric_pays_all_uniform_weak_comparison_slots_and_its_actual_two_nonlinear_cutoff_endpoints
