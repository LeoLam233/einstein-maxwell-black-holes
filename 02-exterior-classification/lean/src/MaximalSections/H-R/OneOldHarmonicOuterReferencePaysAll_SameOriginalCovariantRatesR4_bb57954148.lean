import C30RTod5TheActualUnnormalizedOuterFlatReferencePaysEveryNativeInverseSpatialSlotAndTheSameLorentzFrame
import C30RTod5TheGenuineNearlyFlatHarmonicSpatialGramSuppliesTheActualRawLorentzFrameAndBothExactSwitchEndpointsR3
import C30RTod5TheTrueNonlinearOuterFlatSwitchKeepsUniformOldPressureAndEveryFasterPhysicalMixedInverseColumnR3
import C30RTod5TheActualFasterHarmonicShiftOfTheOldGraphFollowsDirectlyFromItsThreeNearlyEuclideanSpatialRowEquationsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- The genuine far interpolation has a single neighbourhood of
the *old* flat harmonic reference in which every physical cutoff
and the actual inverse mixed row have the full old height prices.
The fast inverse price comes from the fast covariant row in the
same metric, not from a second assumption on the inverse. -/
theorem c30rTod5_the_actual_harmonic_far_threshold_pays_all_cutoff_prices_and_fast_inverse_row_uniquely_from_its_same_original_covariant_matrix
    (u B:ℝ)(up:0<u)(Bp:0≤B):
    let M:C30RTod5AnnulusTensor:=c30rTod5ActualTimeSpatialBlock (-u^2) (1:Matrix Ix3 Ix3 ℝ)
    let m₀:=Real.sqrt (-M.det/2)
    let Mt:=Real.sqrt (1-M.det)
    let ma:=Real.sqrt (-(M⁻¹) 0 0/2)
    let A:=1-(M⁻¹) 0 0
    ∃δ>0,∃K≥0,0<m₀ ∧ 0≤Mt ∧ 0<ma ∧ 0<A ∧
    ∀(G:C30RTod5AnnulusTensor)(χ f:ℝ),dist G M<δ→G.transpose=G→χ∈Icc (0:ℝ) 1→0≤f→
      (∀i:Ix3,|G i.succ 0|≤B*f)→
      let F:=c30rTod5GenuineNativeTemporalCutoff G M χ
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧ (χ=0→F=G) ∧ (χ=1→F=M) ∧
      F.det<0 ∧ F.transpose=F ∧ ((F⁻¹).transpose=F⁻¹) ∧
      m₀≤Real.sqrt (-F.det) ∧ Real.sqrt (-F.det)≤Mt ∧
      0< -(F⁻¹) 0 0 ∧ -(F⁻¹) 0 0≤A ∧ ma≤Real.sqrt (-(F⁻¹) 0 0) ∧
      (∀i:Ix3,|(F⁻¹) i.succ 0|≤K*f) ∧
      ∀p:SpaceModel,
        |-(∑i:Ix3,(F⁻¹) i.succ 0*p i)|≤3*‖p‖ ∧
        (1/2:ℝ)*‖p‖^2≤∑i:Ix3,∑j:Ix3,(F⁻¹) i.succ j.succ*p i*p j:=by
  intro M m₀ Mt ma A
  obtain ⟨Md,Ms,M00,Mi,Mm,L,Lp⟩:=
    c30rTod5_the_outer_original_flat_reference_has_its_exact_inverse_spatial_slots_and_native_lorentz_structure u up
  have Mt' : (M⁻¹) 0 0<0:=by
    rw [M00]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos up)
  let tol:=min (1/18:ℝ) (min (-(M⁻¹) 0 0/2) (-M.det/2))
  obtain ⟨tP,mP,topP,botP,Ap,price⟩:=
    c30rTod5_small_true_outer_matrix_errors_pay_the_uniform_admissible_graph_flux_prices M Md Mt' Mi Mm
  obtain ⟨ε,ep,sharp⟩:=
    c30rTod5_uniform_old_cartesian_pressure_slots_and_the_actual_inverse_shift_are_preserved_by_every_true_flat_cutoff_weight
      M Md Ms Mt' Mm L Lp tol tP
  let U:Set C30RTod5AnnulusTensor:={G|G.det≠0}
  have Uo:IsOpen U:=isClosed_singleton.isOpen_compl.preimage (by fun_prop : Continuous (fun G:C30RTod5AnnulusTensor=>G.det))
  let f0:=fun G:C30RTod5AnnulusTensor=>(G⁻¹) 0 0
  let I:C30RTod5AnnulusTensor→C30RTod5AnnulusTensor:=id
  have fs(i j:Ix4):ContDiffOn ℝ ∞ (fun G:C30RTod5AnnulusTensor=>I G i j) U:=by
    exact ((contDiff_pi.mp ((contDiff_pi.mp (contDiff_id :
      ContDiff ℝ ∞ (id:C30RTod5AnnulusTensor→C30RTod5AnnulusTensor))) i)) j).contDiffOn
  have C:ContinuousOn f0 U:=
    (actualMatrix_inverse_coefficient_contDiffOn U I fs (fun G h=>h) 0 0).continuousOn
  let T:=|(M⁻¹) 0 0|+1
  have Tp:0<T:=by dsimp only [T];positivity
  let V:=U∩(fun G=>|f0 G|)⁻¹' Iio T
  have Vo:IsOpen V:=(continuous_abs.comp_continuousOn C).isOpen_inter_preimage Uo isOpen_Iio
  have Vm:M∈V:=⟨Md.ne,by change abs ((M⁻¹) 0 0) < abs ((M⁻¹) 0 0) + 1;exact lt_add_of_pos_right _ zero_lt_one⟩
  obtain ⟨d,dp,db⟩:=Metric.isOpen_iff.mp Vo M Vm
  let δ:=min ε (min d (1/18:ℝ))
  let K:=6*T*B
  refine ⟨δ,lt_min ep (lt_min dp (by norm_num)),K,by positivity,mP,topP,botP,Ap,?_⟩
  intro G χ q net gs hc hq shift F
  have le₁:δ≤1/18:=(min_le_right _ _).trans (min_le_right _ _)
  have le₂:δ≤d:=(min_le_right _ _).trans (min_le_left _ _)
  have Gt:|(G⁻¹) 0 0|≤T:=(db (net.trans_le le₂)).2.le
  have a(i j:Ix3):|G i.succ j.succ-(if i=j then 1 else 0)|≤(1/18:ℝ):=by
    have P:(M i.succ j.succ)=(if i=j then 1 else 0):=by simp [M,c30rTod5ActualTimeSpatialBlock,Matrix.one_apply]
    have N:= net.le
    rw [dist_eq_norm] at N
    have r:0≤δ:=(norm_nonneg _).trans N
    exact P ▸ (((Matrix.norm_le_iff r).mp N i.succ j.succ).trans le₁)
  obtain ⟨Gd,Gp,Fd,Fp,DD,II,MM⟩:=sharp G χ hc (net.trans_le (min_le_left _ _))
  obtain ⟨J,Jr⟩:=c30rTod5_the_original_harmonic_matrix_with_small_spatial_residue_has_its_own_true_lorentz_frame
    G (isUnit_iff_ne_zero.mpr Gd.ne) gs Gp a
  obtain ⟨F₀,F₁,_,Fs,_,_⟩:=
    c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
      G M χ hc (isUnit_iff_ne_zero.mpr Gd.ne) (isUnit_iff_ne_zero.mpr Md.ne) gs Ms Gp Mt' J L Jr Lp
  have invSys:((F⁻¹).transpose=F⁻¹):=by rw [Matrix.transpose_nonsing_inv,Fs]
  have PP(p:SpaceModel):=price F DD II p
  obtain ⟨_,nd,nu,pt,upper,nt,_,_⟩:=PP (0:SpaceModel)
  have raw:=c30rTod5_the_nearly_euclidean_original_spatial_block_preserves_the_faster_mixed_row_rate_in_the_true_inverse
    G (isUnit_iff_ne_zero.mpr Gd.ne) T B q Bp hq (fun i j=>(a i j).trans (by norm_num)) Gt shift
  refine ⟨Gd,Gp,F₀,F₁,Fd,Fs,invSys,nd,nu,pt,upper,nt,fun i=>(MM i).trans (raw i),?_⟩
  exact fun p=>(PP p).2.2.2.2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_harmonic_far_threshold_pays_all_cutoff_prices_and_fast_inverse_row_uniquely_from_its_same_original_covariant_matrix
