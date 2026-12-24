import C30RSeatEndsTheUnmodifiedDeepPositiveWedgeOfEitherFullOrPartlyMissingHorizonPaysBothActualPowerGraphCurvaturesAndPressureAtItsOwnTrueRadiusBeforeTheLaterDoubleCutR3
import C30RSeatEndsEveryPositiveOrdinaryGaussianWedgeKeepsItsActualSymmetricSharpScreenAndStrictDoubleNormalWeightOnTheEntirePhysicalReceivingAngularFootR2
import C30RSeatEndsTheTrueUnequalRindlerBlowupOfASignedDoubleNormalAxisWithItsOwnPositiveAngularMetricIsTheActualStaticComparisonFourTensorWithoutChoosingAnotherScreenR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem the_true_ordinary_positive_gravity_gaussian_wedge_owns_the_uniform_first_jet_error_of_its_nonlinear_ADM_switch_in_the_actual_unequal_normal_units_of_its_stationary_end
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J₀:ℝ→ℝ×C→M)(κ T₀:ℝ)
 (A:∀i:C,ActualNativeGaussianFermiWriter H J₀ κ T₀ i)(R:∀i,OriginalCountedSignedSharpOrdinaryRoom Q adm (A i))
 (i:C)(Z:Set E)(zc:IsCompact Z)(positive:∀z∈Z,0<axisRead 1 z)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (T K:Set Ω)(op:IsOpen T)(kc:IsCompact K)(kt:K⊆T)
 (admit:∀x∈T,x∈(chartAt Ω i).target ∧ (chartAt Ω i).symm x∈(R i).near)
 (kp:0<κ)(χ:E→ℝ)(χs:ContDiff ℝ ∞ χ):
 let lift:=c30rTod5LiftArmScreen
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let signed:=fun (s:ℝ)(x:Ω)=>(R i).g s (lift x)
 let cap:=fun (s ε:ℝ)(x:Ω)(w:E)=>let q:=signed s (x+ε • (axisRead 2 w,axisRead 3 w));c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*q 0 1) (κ*w 1) (actualRindlerAngularBlock q) 0
 let raw:=fun (s ε:ℝ)(x:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ i) Q s ε (lift x) ψ
 ∃δ>0,∃B≥0,∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Ioo (0:ℝ) δ,∀w∈Z,
   lift x+ε • ψ w∈(R i).O ∧ 0<(lift x+ε • ψ w) 0 ∧ 0<(lift x+ε • ψ w) 1 ∧
   ((x+ε • (axisRead 2 w,axisRead 3 w))∈T→
   ‖actualPhysicalFullMetricJet (fun u=>c30rTod5GenuineNativeTemporalCutoff (raw s ε x u) (cap s ε x u) (χ u)) w-
     actualPhysicalFullMetricJet (cap s ε x) w‖≤B*ε):=by
 intro lift ψ signed cap raw
 obtain ⟨_,owned⟩:=the_true_physical_signed_ordinary_horizon_screen_transports_to_every_angular_foot_of_its_own_receiving_room_without_a_second_chosen_cap_or_an_external_positive_metric H adm Q J₀ κ T₀ A R i T admit
 let K':=lift '' K
 have ls:Continuous lift:=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 have compact:IsCompact K':=kc.image ls
 have iko:K'⊆(R i).O:=by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨tar,see⟩:=admit x (kt hx)
    have inK:lift x∈(R i).K:=by simpa only [lift,(chartAt Ω i).right_inv tar] using (R i).cast_foot ((chartAt Ω i).symm x) see
    change lift x∈(R i).O
    have ok:=(R i).inside (lift x) inK 0 ⟨le_rfl,(R i).pos.le⟩
    rw [zero_smul,add_zero] at ok;exact ok
 have axes:∀q∈K',q 0=0 ∧ q 1=0:=by
   rintro _ ⟨x,hx,rfl⟩;simp [lift,c30rTod5LiftArmScreen,eAxis]
 have sy:∀s∈Icc (0:ℝ) 1,∀q∈K',Matrix.transpose ((R i).g s q)=(R i).g s q:=by
   rintro s hs _ ⟨x,hx,rfl⟩
   obtain ⟨h,hp,G,sy,po,read⟩:=owned s hs x (kt hx)
   ext a b;change (R i).g s (lift x) b a=(R i).g s (lift x) a b
   exact (read b a).trans (Eq.trans (by rw [sy (eAxis b 2,eAxis b 3) (eAxis a 2,eAxis a 3)];ring) (read a b).symm)
 have axis(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(x:Ω)(hx:x∈T):0<signed s x 0 1 ∧ 0<(actualRindlerAngularBlock (signed s x)).det ∧
    ∀w:E,let J:=normalizedRindlerShapeJacobian ψ w
    J.transpose * signed s x * J=c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*signed s x 0 1) (κ*w 1) (actualRindlerAngularBlock (signed s x)) 0:=by
   obtain ⟨h,hp,G,sG,pG,read⟩:=owned s ss x hx
   have Q₀:=the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen (signed s x) h G hp sG pG read
   exact ⟨Q₀.1,Q₀.2.1,Q₀.2.2.2 μ ν κ⟩
 have safe:∀s∈Icc (0:ℝ) 1,∀q∈K',∀w∈Z,originalRindlerPhysicalAngularZoom (R i).g ψ actualRindlerAngularIncrement (0,(s,q),w)∈genuineTemporalTerminalMatrixRoom:=by
   rintro s ss _ ⟨x,hx,rfl⟩ w hw
   obtain ⟨wp,dp,e⟩:=axis s ss x (kt hx)
   let Γ:=2*μ*ν*signed s x 0 1
   let v:=κ*w 1
   have gp:0<Γ:=by dsimp only [Γ];positivity
   have vp:0<v:=mul_pos kp (positive w hw)
   have phys:=c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns Γ v (actualRindlerAngularBlock (signed s x)) 0 gp vp dp
   simp only [originalRindlerPhysicalAngularZoom,zero_smul,add_zero]
   rw [e w]
   constructor
   · rw [phys.1];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (mul_pos gp vp))) dp
   · have col:((c30rTod5RindlerStationaryPhysicalMatrix Γ v (actualRindlerAngularBlock (signed s x)) 0)⁻¹) 0 0=(-1)/(Γ*v^2):=phys.2.2.1 0
     rw [col];exact div_neg_of_neg_of_pos (by norm_num) (mul_pos gp (sq_pos_of_pos vp))
 obtain ⟨δ,dp,B,bp,est⟩:=the_same_genuine_signed_rindler_spacetime_writer_its_literal_canonical_Ernst_tensor_and_its_actual_moving_axis_model_pay_the_nonlinear_ADM_switch_price_without_any_restriction_on_the_rest_of_the_original_core (actualArmSpacetimeRead J₀ κ i) Q (R i).g (R i).O K' Z (R i).O.isOpen compact zc iko axes positive μ ν κ mp np (R i).signed (R i).physical sy χ χs safe
 refine ⟨δ,dp,B,bp,?_⟩
 intro s ss x hx ε he w hw
 obtain ⟨wo,wa,wb,jet⟩:=est s ss _ ⟨x,hx,rfl⟩ ε he w hw
 refine ⟨wo,wa,wb,?_⟩
 intro ft
 let ax:=fun u:E=>originalRindlerPhysicalAngularZoom (R i).g ψ actualRindlerAngularIncrement (ε,(s,lift x),u)
 let foot:=fun u:E=>x+ε • (axisRead 2 u,axisRead 3 u)
 have fc:Continuous foot:=continuous_const.add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have germ:ax=ᶠ[𝓝 w]cap s ε x:=by
   filter_upwards [fc.continuousAt (op.mem_nhds ft)] with u hu
   have id:lift x+ε • actualRindlerAngularIncrement u=lift (foot u):=by
     apply PiLp.ext;intro k;fin_cases k <;>simp [foot,lift,actualRindlerAngularIncrement,c30rTod5LiftArmScreen,eAxis]
   let j:=normalizedRindlerShapeJacobian ψ u
   change j.transpose*((R i).g s (lift x+ε • actualRindlerAngularIncrement u))*j=_
   rw [id];exact (axis s ss (foot u) hu).2.2 u
 have jm:(fun u=>c30rTod5GenuineNativeTemporalCutoff (raw s ε x u) (ax u) (χ u))=ᶠ[𝓝 w](fun u=>c30rTod5GenuineNativeTemporalCutoff (raw s ε x u) (cap s ε x u) (χ u)):=germ.mono (fun u hu=>congrArg (fun A=>c30rTod5GenuineNativeTemporalCutoff (raw s ε x u) A (χ u)) hu)
 have jeq {G H:Cov2}(h:G=ᶠ[𝓝 w]H):actualPhysicalFullMetricJet G w=actualPhysicalFullMetricJet H w:=
   Prod.ext h.self_of_nhds (funext fun k=>congrArg (fun j:E→L[ℝ]Matrix Ix4 Ix4 ℝ=>j (eAxis k)) h.fderiv_eq)
 rw [←jeq jm,←jeq germ];exact jet
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_ordinary_positive_gravity_gaussian_wedge_owns_the_uniform_first_jet_error_of_its_nonlinear_ADM_switch_in_the_actual_unequal_normal_units_of_its_stationary_end
