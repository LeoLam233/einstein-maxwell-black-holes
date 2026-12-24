import C30RSeatEndsTheTransformedFourMetricAtEveryFootOfAnySignedMixedCapIsReadByThatSamePhysicalMarksMeasuredScreenItsTrueAngularVelocityAndItsThreeOriginalADMTraces
import C30RTod5TheActualMixedEndNormalBlockHasItsLiteralRindlerValueAtEveryAngleOfEachOriginalReceivingRoom
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem in_the_actual_receiving_angle_the_whole_transformed_mixed_corner_on_every_mark_is_exactly_the_two_normal_block_plus_the_canonical_rank_one_cap_of_its_own_raw_screen_and_its_own_stationary_velocity
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(R:∀i,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (U:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→ℝ×ℝ×ℝ)
 (trueRead:∀i,∀y∈(U i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((U i).E₀ q,(U i).B₀ q,(U i).Ψ₀ q))
 (i y:C)(iy:y∈(R i).near)(df:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y))(ai:y∈(A i).near)(di:DifferentiableAt ℝ (fun t:ℝ=>(A i).θ (F (t,y))) 0)(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
 let q:=c30rTod5LiftArmScreen ((A i).θ y)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram (A i).g ((A i).θ y)
 let V:=deriv (fun t:ℝ=>(A i).θ (F (t,y))) 0
 let l:=actualAngularCapJitter s
 let L:=actualAngularCapCanonicalFactor s (γ V V) (tr y).1 (tr y).2.1 (tr y).2.2
 ∀u v:E,chartB ((R i).g s) q u v=L*((u 0*v 1+u 1*v 0)/2+
    c30rTod5NativeSharpEndScreen γ V l (u 2,u 3) (v 2,v 3)):=by
  intro q γ V l L u v
  let f:=((A y).θ∘(A i).θ.symm:Ω→Ω)
  let h:=fun t:ℝ=>(A i).θ (F (t,y))
  let k:=fun t:ℝ=>(A y).θ (F (t,y))
  let D:=fderiv ℝ f ((A i).θ y)
  let J:=actualMixedBothNormalAngularColumn D
  let x:=c30rTod5LiftArmScreen ((A y).θ y)
  let b:=chartB (A y).g x
  let vi:=c30rTod5LiftArmScreen V
  let vy:=c30rTod5LiftArmScreen (deriv k 0)
  have h0:h 0=(A i).θ y:=by dsimp [h];rw [id₀]
  have f0:HasFDerivAt f D (h 0):=by rw [h0];exact df.hasFDerivAt
  have d0:HasDerivAt h V 0:=di.hasDerivAt
  have cont:ContinuousAt (fun t:ℝ=>F (t,y)) 0:=(fc.comp (continuous_id.prodMk continuous_const)).continuousAt
  have near:∀ᶠ t:ℝ in 𝓝 0,F (t,y)∈(A i).θ.source:=cont ((A i).θ.open_source.mem_nhds (by change F (0,y)∈(A i).θ.source;rw [id₀ y];exact (A i).use ai))
  have move:f∘h=ᶠ[𝓝 0]k:=by
    filter_upwards [near] with t ht
    exact congrArg (A y).θ ((A i).θ.left_inv ht)
  have derivMove:D V=deriv k 0:=((f0.comp_hasDerivAt 0 d0).congr_of_eventuallyEq move.symm).deriv.symm
  have full(a:E):J a=c30rTod5MixedFullPhysicalAngularRechart D a:=by
    change WithLp.toLp 2 ![a 0,a 1,(D (a 2,a 3)).1,(D (a 2,a 3)).2]=a 0 • eAxis 0+a 1 • eAxis 1+((D (a 2,a 3)).1 • eAxis 2+(D (a 2,a 3)).2 • eAxis 3)
    apply PiLp.ext;intro m;fin_cases m <;>simp [eAxis]
  have vi0:vi 0=0∧vi 1=0∧(vi 2,vi 3)=V:=by simp [vi,c30rTod5LiftArmScreen,eAxis]
  have carry:J vi=vy:=by
    change WithLp.toLp 2 ![vi 0,vi 1,(D (vi 2,vi 3)).1,(D (vi 2,vi 3)).2]=_
    rw [vi0.1,vi0.2.1,vi0.2.2,derivMove]
    apply PiLp.ext;intro m;fin_cases m <;>simp [vy,c30rTod5LiftArmScreen,eAxis]
  have same(a z:E):b (J a) (J z)=chartB (A i).g q a z:=by
    rw [full,full]
    exact c30rTod5_two_actual_mixed_rindler_charts_have_the_same_full_original_normal_and_angular_gram_at_each_actual_shared_label H G κ (A i) (A y) y ai (A y).center df a z
  have raw(a z:E):chartB (A i).g q a z=(a 0*z 1+a 1*z 0)/2+γ (a 2,a 3) (z 2,z 3):=
    c30rTod5_the_same_mixed_room_has_the_original_rindler_normal_block_and_its_own_screen_at_every_actual_overlap_label H G κ i y (A i) (A y) ai df a z
  have row(a:E):b vy (J a)=γ V (a 2,a 3):=by
    rw [←carry,same,raw,vi0.1,vi0.2.1,vi0.2.2];ring
  have speed:b vy vy=γ V V:=by calc
    b vy vy=b vy (J vi):=congrArg (b vy) carry.symm
    _=γ V (vi 2,vi 3):=row vi
    _=γ V V:=by rw [vi0.2.2]
  have phys:=the_entire_true_parameter_dependent_mixed_tensor_at_every_label_of_any_registered_signed_room_is_computed_from_the_same_original_three_potentials_and_physical_angle_at_that_label H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i y iy df s hs u v
  change chartB ((R i).g s) q u v=actualAngularCapCanonicalFactor s (b vy vy) (tr y).1 (tr y).2.1 (tr y).2.2 *
     (b (J u) (J v)-l*(2+l*(b vy vy))/(1+l*(b vy vy))^2*b vy (J u)*b vy (J v)) at phys
  rw [speed,same,raw,row,row] at phys
  rw [phys]
  change _=L*((u 0*v 1+u 1*v 0)/2+(γ (u 2,u 3) (v 2,v 3)-
   (l*(2+l*γ V V)/(1+l*γ V V)^2)*(γ V (u 2,u 3)*γ V (v 2,v 3))))
  dsimp only [L]
  ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.in_the_actual_receiving_angle_the_whole_transformed_mixed_corner_on_every_mark_is_exactly_the_two_normal_block_plus_the_canonical_rank_one_cap_of_its_own_raw_screen_and_its_own_stationary_velocity
