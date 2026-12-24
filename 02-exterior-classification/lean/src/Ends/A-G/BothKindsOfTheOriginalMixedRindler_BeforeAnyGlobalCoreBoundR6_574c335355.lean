import C30RSeatEndsTheActualPositiveRindlerWedgeWriterAndItsCanonicallyWeightedMovingAxisCapHaveOneUniformLinearMetricAndDerivativeErrorAfterTheirLiteralNonlinearStationarySwitchR2
import C30RSeatEndsTheGenuineMovingAngularFootOfATwoRatioRindlerBlowupHasItsActualCanonicalStaticMatrixAndStrictTimeInverseUsingOnlyTheThreeOriginalTracesAndPositiveScreenR2
import C30RSeatEndsEveryMarkInTheSameReceivingRindlerChartHasItsOwnStrictlyPositiveAngularScreenFromItsTrueSharedMaterialReadingAndTheActualInverseAngleTransition
import C30RSeatEndsBothKindsOfTheActualMixedEndPayTheUniformCanonicalFirstJetAgainstTheirPhysicalRankOneRindlerCapAtTheVerySameMovingReceivingAngleOnEveryPositiveRatioBandR2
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

theorem both_kinds_of_mixed_physical_rindler_end_have_the_actual_first_derivative_price_for_the_nonlinear_ADM_transition_on_their_own_original_receiver_and_moving_parameterized_axis_cap
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(R:∀i,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (U:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→ℝ×ℝ×ℝ)
 (trueRead:∀i,∀y∈(U i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((U i).E₀ q,(U i).B₀ q,(U i).Ψ₀ q))
 (i:C)(Z:Set E)(zc:IsCompact Z)(positive:∀z∈Z,0<axisRead 1 z)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (T K:Set Ω)(op:IsOpen T)(kc:IsCompact K)(kt:K⊆T)
 (admit:∀x∈T,x∈(A i).θ.target ∧ (A i).θ.symm x∈(A i).near ∧ (A i).θ.symm x∈(R i).near)
 (charts:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) x)
 (reverse:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A i).θ∘(A y).θ.symm) ((A y).θ y))
 (kp:0<κ)(χ:E→ℝ)(χs:ContDiff ℝ ∞ χ)
 (motion:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ (fun t:ℝ=>(A i).θ (F (t,y))) 0):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let γ:=c30rTod5GenuineMixedLimitingAngularGram (A i).g
 let V:=fun x:Ω=>deriv (fun t:ℝ=>(A i).θ (F (t,(A i).θ.symm x))) 0
 let C₀:=fun (s:ℝ)(x:Ω)(k l:Ix4)=>
   let u:=eAxis k;let w:=eAxis l;let y:=(A i).θ.symm x
   actualAngularCapCanonicalFactor s (γ x (V x) (V x)) (tr y).1 (tr y).2.1 (tr y).2.2 *
    ((u 0*w 1+u 1*w 0)/2+c30rTod5NativeSharpEndScreen (γ x) (V x) (actualAngularCapJitter s) (u 2,u 3) (w 2,w 3))
 ∃η₀>0,∃B≥0,∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Ioo (0:ℝ) η₀,∀z∈Z,
      x+ε • (axisRead 2 z,axisRead 3 z)∈T ∧
      c30rTod5LiftArmScreen x+ε • ψ z∈(R i).O ∧
      0<(c30rTod5LiftArmScreen x+ε • ψ z) 0 ∧ 0<(c30rTod5LiftArmScreen x+ε • ψ z) 1 ∧
      let raw:=actualRindlerShrunkFourTensor (A i).X Q s ε (c30rTod5LiftArmScreen x) ψ
      let cap:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ x ε s
      ‖actualPhysicalFullMetricJet (fun u=>c30rTod5GenuineNativeTemporalCutoff (raw u) (cap u) (χ u)) z-
       actualPhysicalFullMetricJet (actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ x ε s) z‖≤B*ε:=by
 intro ψ γ V C₀
 let S':=c30rTod5LiftArmScreen
 let f:=fun x:Ω=>(A i).θ.symm x
 let t:=fun x:Ω=>tr (f x)
 have fo(x:Ω)(hx:x∈K):S' x∈(R i).K:=by
   obtain ⟨xt,_,ry⟩:=admit x (kt hx)
   simpa only [S',f,(A i).θ.right_inv xt] using (R i).cast_foot (f x) ry
 have onAxis(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:Ω)(hx:x∈T):(R i).g s (S' x)=C₀ s x:=by
    let y:=(A i).θ.symm x
    obtain ⟨tar,ar,sr⟩:=admit x hx
    have xy:(A i).θ y=x:=(A i).θ.right_inv tar
    have actD:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y):=xy.symm ▸ charts x hx
    have got:=in_the_actual_receiving_angle_the_whole_transformed_mixed_corner_on_every_mark_is_exactly_the_two_normal_block_plus_the_canonical_rank_one_cap_of_its_own_raw_screen_and_its_own_stationary_velocity H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i y sr actD ar (motion x hx) s hs
    ext k l
    simpa only [xy,chartB_axes] using got (eAxis k) (eAxis l)

 have angle(x:Ω)(hx:x∈T):(∀u v,γ x u v=γ x v u) ∧ ∀u,u≠0→0<γ x u u:=by
   let y:=f x
   obtain ⟨xt,ay,_⟩:=admit x hx
   have eq:(A i).θ y=x:=(A i).θ.right_inv xt
   have ds:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y):=eq.symm ▸ charts x hx
   have w:=the_original_signed_rindler_screen_is_strictly_positive_at_every_physical_mark_in_each_genuine_receiving_chart H G κ (A i) (A y) ay ds (reverse x hx)
   rw [eq] at w;exact w
 have sc:Continuous S':=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 let L:=S' '' K
 have kc':IsCompact L:=kc.image sc
 have os:L⊆(R i).O:=by
   rintro _ ⟨x,hx,rfl⟩
   have insideProof :=(R i).inside (S' x) (fo x hx) 0 ⟨le_rfl,(R i).pos.le⟩
   rw [zero_smul,add_zero] at insideProof
   exact insideProof
 have axes:∀c∈L,c 0=0∧c 1=0:=by
   rintro _ ⟨x,hx,rfl⟩;simp [S',c30rTod5LiftArmScreen,eAxis]
 have sy:∀s∈Icc (0:ℝ) 1,∀c∈L,Matrix.transpose ((R i).g s c)=(R i).g s c:=by
   rintro s hs _ ⟨x,hx,rfl⟩
   rw [onAxis s hs x (kt hx)]
   obtain ⟨sg,pg⟩:=angle x (kt hx)
   have l0:0≤actualAngularCapJitter s:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
   have sym:=(c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry (γ x) sg pg (V x) (actualAngularCapJitter s) l0).2.1
   ext a b
   change _*((eAxis b 0*eAxis a 1+eAxis b 1*eAxis a 0)/2+_) = _*((eAxis a 0*eAxis b 1+eAxis a 1*eAxis b 0)/2+_)
   rw [sym (eAxis b 2,eAxis b 3) (eAxis a 2,eAxis a 3)];ring
 have safe:∀s∈Icc (0:ℝ) 1,∀c∈L,∀z∈Z,originalRindlerPhysicalAngularZoom (R i).g ψ actualRindlerAngularIncrement (0,(s,c),z)∈genuineTemporalTerminalMatrixRoom:=by
   rintro s hs _ ⟨x,hx,rfl⟩ z hz
   have r:originalRindlerPhysicalAngularZoom (R i).g ψ actualRindlerAngularIncrement (0,(s,S' x),z)=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ x 0 s z:=by
     simp only [originalRindlerPhysicalAngularZoom,actualMeasuredRindlerCapInItsMovingAngularRatio,zero_smul,add_zero,onAxis s hs x (kt hx)]
   rw [r]
   obtain ⟨aa,ab⟩:=angle x (kt hx)
   have a:=the_original_moving_rindler_cap_in_the_true_ratio_coordinates_pays_its_entire_physical_metric_and_inverse_clock_at_every_positive_radial_and_angular_foot γ V t μ ν κ 0 s x z mp np kp (positive z hz) hs
   simp only [zero_smul,add_zero] at a
   exact (a aa ab).2.2.1
 obtain ⟨a,ap,B,bp,est⟩:=the_same_genuine_signed_rindler_spacetime_writer_its_literal_canonical_Ernst_tensor_and_its_actual_moving_axis_model_pay_the_nonlinear_ADM_switch_price_without_any_restriction_on_the_rest_of_the_original_core
      (A i).X Q (R i).g (R i).O L Z (R i).O.isOpen kc' zc os axes positive μ ν κ mp np (R i).signed (R i).physical sy χ χs safe
 obtain ⟨b,bb,_,_,cover⟩:=the_actual_wholly_attained_and_partly_missing_rindler_ends_have_the_full_physical_metric_jet_price_against_the_canonical_screen_and_its_true_angular_velocity_on_one_moving_native_angular_room
      H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i Z zc positive μ ν mp np T K op kc kt admit charts motion
 refine ⟨min a b,lt_min ap bb,B,bp,?_⟩
 intro s hs x hx ε he z hz
 have h₁:ε∈Ioo (0:ℝ) a:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
 have h₂:ε∈Ioo (0:ℝ) b:=⟨he.1,he.2.trans_le (min_le_right _ _)⟩
 obtain ⟨live,pa,pb,bound⟩:=est s hs _ ⟨x,hx,rfl⟩ ε h₁ z hz
 have foot:= (cover s hs x hx ε h₂ z hz).1
 refine ⟨foot,live,pa,pb,?_⟩
 let raw:=actualRindlerShrunkFourTensor (A i).X Q s ε (S' x) ψ
 let ax:=fun u:E=>originalRindlerPhysicalAngularZoom (R i).g ψ actualRindlerAngularIncrement (ε,(s,S' x),u)
 let cap:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ x ε s
 let move:=fun u:E=>x+ε • (axisRead 2 u,axisRead 3 u)
 have mc:Continuous move:=(continuous_const (y:=x)).add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have germ:ax=ᶠ[𝓝 z]cap:=by
   filter_upwards [mc.continuousAt.preimage_mem_nhds (op.mem_nhds foot)] with j hj
   have id:S' x+ε • actualRindlerAngularIncrement j=S' (move j):=by
     apply PiLp.ext;intro k;fin_cases k <;>simp [move,S',actualRindlerAngularIncrement,c30rTod5LiftArmScreen,eAxis]
   let J:=normalizedRindlerShapeJacobian ψ j
   change J.transpose * ((R i).g s (S' x+ε • actualRindlerAngularIncrement j)) * J =
     J.transpose * (show Matrix Ix4 Ix4 ℝ from C₀ s (move j)) * J
   rw [id,onAxis s hs _ hj]
 have mix:(fun u=>c30rTod5GenuineNativeTemporalCutoff (raw u) (ax u) (χ u))=ᶠ[𝓝 z](fun u=>c30rTod5GenuineNativeTemporalCutoff (raw u) (cap u) (χ u)):=germ.mono (fun u h=>congrArg (fun G=>c30rTod5GenuineNativeTemporalCutoff (raw u) G (χ u)) h)
 have jetEq {B₁ B₂:Cov2}(eq:B₁=ᶠ[𝓝 z]B₂):actualPhysicalFullMetricJet B₁ z=actualPhysicalFullMetricJet B₂ z:=
   Prod.ext eq.self_of_nhds (funext fun k=>congrArg (fun x:E→L[ℝ]Matrix Ix4 Ix4 ℝ=>x (eAxis k)) eq.fderiv_eq)
 change ‖actualPhysicalFullMetricJet (fun u=>c30rTod5GenuineNativeTemporalCutoff (raw u) (cap u) (χ u)) z-actualPhysicalFullMetricJet cap z‖≤B*ε
 rw [←jetEq mix,←jetEq germ]
 exact bound
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_kinds_of_mixed_physical_rindler_end_have_the_actual_first_derivative_price_for_the_nonlinear_ADM_transition_on_their_own_original_receiver_and_moving_parameterized_axis_cap
