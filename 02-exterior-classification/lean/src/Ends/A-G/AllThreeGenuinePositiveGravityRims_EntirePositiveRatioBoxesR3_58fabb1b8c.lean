import C30RSeatEndsThePhysicalSignedRindlerWriterAndItsAxisCapHaveUniformLinearFirstJetErrorOnTheSameTrueShrinkingAngularAndNormalAnnulusR3
import C30RSeatEndsTheSameOriginalOrdinaryAndMixedPositiveGravityRimsHaveAGenuineCommonFiniteAngularCoverAndUniformAbsoluteNegativeClockDualForTheWholeCanonicalSharpFamilyR2

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "A4" => (Matrix Ix4 Ix4 ℝ)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}

/-- Evaluated literally on the genuine positive material writer, even
where its signed completion has no physical zero event. -/
def actualRindlerShrunkFourTensor (X:E→M)(Q:ActualNormalizedErnstPotentials H)(s ε:ℝ)(c:E)(ψ:E→E)(z:E):A4:=
 let f:=fun w:E=>c+ε • ψ w
 let J:=normalizedRindlerShapeJacobian f z
 (ε⁻¹^2) • (J.transpose*restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) (f z)*J)

def ActualPositiveRatioPriceOfTheOriginalRindlerWriter (X:E→M)(Q:ActualNormalizedErnstPotentials H)
 (g:ℝ→Cov2)(O K Z:Set E)(μ ν κ:ℝ):Prop:=
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 ∃d>0,∃B≥0,∀s∈Icc (0:ℝ) 1,∀c∈K,∀ε∈Ioo (0:ℝ) d,∀z∈Z,
    c+ε • ψ z∈O ∧ 0<(c+ε • ψ z) 0 ∧ 0<(c+ε • ψ z) 1 ∧
    let G:=actualRindlerShrunkFourTensor X Q s ε c ψ
    let H₀:=fun w:E=>originalRindlerPhysicalAngularZoom g ψ actualRindlerAngularIncrement (ε,(s,c),w)
    ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet H₀ z‖≤B*ε

private theorem physical (X:E→M)(Q:ActualNormalizedErnstPotentials H)(g:ℝ→Cov2)(O K Z:Set E)
 (op:IsOpen O)(kc:IsCompact K)(zc:IsCompact Z)(ki:K⊆O)(axes:∀c∈K,c 0=0∧c 1=0)
 (pos:∀z∈Z,0<axisRead 1 z)(μ ν κ:ℝ)(mp:0<μ)(np:0<ν)
 (gs:∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun u:ℝ×E=>g u.1 u.2 k l) (s,z))
 (read:∀s∈Icc (0:ℝ) 1,∀z∈O,0<z 0→0<z 1→g s z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z):
 ActualPositiveRatioPriceOfTheOriginalRindlerWriter X Q g O K Z μ ν κ:=by
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let K':=(Icc (0:ℝ) 1×ˢK)×ˢZ
 obtain ⟨ps,vs⟩:=both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ
 obtain ⟨b,bp,B,B0,est⟩:=a_true_signed_physical_rindler_metric_has_linear_first_jet_error_against_its_own_angular_axis_model_after_the_actual_normal_and_angular_blowup
   g K' ((isCompact_Icc.prod kc).prod zc) ψ actualRindlerAngularIncrement ps vs (fun p hp=>gs p.1.1 hp.1.1 _ (ki hp.1.2))
 obtain ⟨a,ap,ao⟩:=kc.exists_cthickening_subset_open op ki
 obtain ⟨m,mb⟩:=zc.exists_bound_of_continuousOn ps.continuous.continuousOn
 let T:=max 0 m+1
 have tp:0<T:=by dsimp only [T];positivity
 refine ⟨min b (a/T),lt_min bp (div_pos ap tp),B,B0,?_⟩
 intro s hs c hc ε ep z hz
 let f:=fun w:E=>c+ε • ψ w
 have small:ε*‖ψ z‖≤a:=by
   have eq:= (lt_div_iff₀ tp).mp (ep.2.trans_le (min_le_right _ _))
   have le:‖ψ z‖≤T:=(mb z hz).trans ((le_max_right 0 m).trans (le_add_of_nonneg_right zero_le_one))
   exact (mul_le_mul_of_nonneg_left le ep.1.le).trans eq.le
 have ho:f z∈O:=by
   apply ao
   apply mem_cthickening_of_dist_le _ c _ K hc
   simpa [f,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos ep.1] using small
 have fa:0<(f z) 0:=by
   have aeq:(f z) 0=ε*(μ*axisRead 1 z*Real.exp (κ*axisRead 0 z)):=by
     simp [f,ψ,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,(axes c hc).1]
   rw [aeq];exact mul_pos ep.1 (mul_pos (mul_pos mp (pos z hz)) (Real.exp_pos _))
 have fb:0<(f z) 1:=by
   have beq:(f z) 1=ε*(ν*axisRead 1 z*Real.exp (-(κ*axisRead 0 z))) :=by
     simp [f,ψ,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,(axes c hc).2]
   rw [beq];exact mul_pos ep.1 (mul_pos (mul_pos np (pos z hz)) (Real.exp_pos _))
 refine ⟨ho,fa,fb,?_⟩
 let raw:=actualRindlerShrunkFourTensor X Q s ε c ψ
 let ff:=fun w:E=>originalRindlerPhysicalAngularZoom g ψ ψ (ε,(s,c),w)
 have pc:Continuous ψ:=ps.continuous
 have fc:Continuous f:=by
   change Continuous ((fun _ : E=>c)+(fun _ : E=>ε) • ψ)
   exact continuous_const.add ((continuous_const : Continuous (fun _ : E=>ε)).smul pc)
 have pa:Continuous (fun w:E=>(f w) 0):=(axisRead 0).continuous.comp fc
 have pb:Continuous (fun w:E=>(f w) 1):=(axisRead 1).continuous.comp fc
 have tg:raw=ᶠ[𝓝 z]ff:=by
   filter_upwards [fc.continuousAt.preimage_mem_nhds (op.mem_nhds ho),
     pa.continuousAt.preimage_mem_nhds (Ioi_mem_nhds fa),pb.continuousAt.preimage_mem_nhds (Ioi_mem_nhds fb)] with w hw ha hb
   change (ε⁻¹^2) • ((normalizedRindlerShapeJacobian f w).transpose*
     restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) (f w)*normalizedRindlerShapeJacobian f w)=_
   rw [←read s hs _ hw ha hb]
   exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius
      (g s) ψ c w ε ep.1.ne' (ps.contDiffAt.differentiableAt (by simp))
 have jr:actualPhysicalFullMetricJet raw z=actualPhysicalFullMetricJet ff z:=
   Prod.ext tg.self_of_nhds (funext fun k=>congrArg (fun T:E→L[ℝ]A4=>T (eAxis k)) tg.fderiv_eq)
 change ‖actualPhysicalFullMetricJet raw z-actualPhysicalFullMetricJet (fun w:E=>originalRindlerPhysicalAngularZoom g ψ actualRindlerAngularIncrement (ε,(s,c),w)) z‖≤B*ε
 rw [jr]
 exact est ε ⟨ep.1.le,ep.2.le.trans (min_le_left _ _)⟩ ((s,c),z) ⟨⟨hs,hc⟩,hz⟩

theorem the_actual_wholly_attained_and_partly_missing_rindler_writers_have_the_full_canonical_first_jet_price_on_their_own_compact_shrinking_angular_and_positive_normal_ratio_window
 (Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y κ i}
 (B:OriginalCountedSignedSharpRindlerRoom Q adm A)(μ ν k:ℝ)(mp:0<μ)(np:0<ν)(Z:Set E)(zc:IsCompact Z)(pos:∀z∈Z,0<axisRead 1 z):
 ActualPositiveRatioPriceOfTheOriginalRindlerWriter A.X Q B.g B.O B.K Z μ ν k:=by
 apply physical _ _ _ B.O B.K Z B.O.isOpen B.compact_foot zc _ B.origin pos μ ν k mp np B.signed B.physical
 intro c hc;change c∈B.O;simpa only [zero_smul,add_zero] using B.inside c hc 0 ⟨le_rfl,B.pos.le⟩

theorem the_ordinary_normalized_positive_gravity_gaussian_writer_itself_has_the_full_canonical_first_jet_price_at_the_two_true_unequal_normal_ratios_on_its_shrinking_angular_room
 [ChartedSpace Ω C](Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}
 (B:OriginalCountedSignedSharpOrdinaryRoom Q adm A)(μ ν k:ℝ)(mp:0<μ)(np:0<ν)(Z:Set E)(zc:IsCompact Z)(pos:∀z∈Z,0<axisRead 1 z):
 ActualPositiveRatioPriceOfTheOriginalRindlerWriter (actualArmSpacetimeRead J κ i) Q B.g B.O B.K Z μ ν k:=by
 apply physical _ _ _ B.O B.K Z B.O.isOpen B.compact_foot zc _ B.origin pos μ ν k mp np B.signed B.physical
 intro c hc;change c∈B.O;simpa only [zero_smul,add_zero] using B.inside c hc 0 ⟨le_rfl,B.pos.le⟩

#print axioms the_actual_wholly_attained_and_partly_missing_rindler_writers_have_the_full_canonical_first_jet_price_on_their_own_compact_shrinking_angular_and_positive_normal_ratio_window
#print axioms the_ordinary_normalized_positive_gravity_gaussian_writer_itself_has_the_full_canonical_first_jet_price_at_the_two_true_unequal_normal_ratios_on_its_shrinking_angular_room
end
end EMClassification.C30RSeatEnds