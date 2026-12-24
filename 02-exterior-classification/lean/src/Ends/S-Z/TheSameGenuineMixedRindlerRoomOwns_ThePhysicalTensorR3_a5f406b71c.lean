import C30RSeatEndsTheLiteralCanonicalErnstDeformationOfEachActuallyCountedFullOrPartialMixedEndAlreadyHasItsJointSmoothSignedMetricAndExactReducedNormalScreenAtItsOriginalCornerR2
import C30RSeatEndsTheActualFiniteStationaryPeriodOfTheSameCanonicalSharpMetricPaysEveryNondegenerateDiagonalCoframeWordWithOneConstantUniformInItsWholeDeformationParameterR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


structure OriginalCountedSignedSharpRindlerRoom {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ){Y:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H Y κ i) where
 O : Opens E
 near : Set C
 K : Set E
 d : ℝ
 vel : E→E
 electric : E→ℝ
 magnetic : E→ℝ
 twist : E→ℝ
 g : ℝ→Cov2
 pos : 0<d
 open_near : IsOpen near
 center : i∈near
 chart : near⊆A.θ.source
 domain : (O:Set E)⊆A.O
 compact_foot : IsCompact K
 origin : ∀z∈K,z 0=0∧z 1=0
 cast_foot : ∀y∈near,c30rTod5LiftArmScreen (A.θ y)∈K
 inside : ∀z∈K,∀r∈Icc (0:ℝ) d,z+r • (eAxis 0+eAxis 1)∈O
 native : ∀z∈O,0<z 0→0<z 1→mfderiv STModel STModel A.X z (vel z)=H.T (A.X z) ∧
   electric z=adm.electric (A.X z)∧magnetic z=adm.magnetic (A.X z)∧twist z=adm.twist (A.X z)
 signed : ∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 k l) (s,z)
 physical : ∀s∈Icc (0:ℝ) 1,∀z∈O,0<z 0→0<z 1→g s z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Q s) z
 exact_zero : let x:=c30rTod5LiftArmScreen (A.θ i)
   let β:=physicalSharpArmAxis
   let γ:=fun u w:Ω=>chartB A.g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
   ∀s∈Icc (0:ℝ) 1,let l:=(1-s)/(1+s)
   let f:= -γ (β (vel x)) (β (vel x))
   let q:=1-l*f
   let u₀:=(1-f+(electric x)^2+(magnetic x)^2)/2
   let D:=(u₀+s*(1-u₀))^2+((s-1)*(twist x)/2)^2
   let L:=(D/q)^(-(2/3):ℝ)*D
   let co:=l*(2-l*f)/q^2
   0<q ∧ 0<D ∧ 0<L ∧ ∀k j:Ix4,g s x k j=
    L*((eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)/2+
       (γ (β (eAxis k)) (β (eAxis j))-co*γ (β (vel x)) (β (eAxis k))*γ (β (vel x)) (β (eAxis j))))
 order : ∀I:List Ix4,∀k l:Ix4,
   let m:ℝ:=((actualFaceBoostExponent k+actualFaceBoostExponent l:ℤ):ℝ)
   let u:=fun (s:ℝ)=>originalMixedPhysicalCoframeWord κ m I (fun z=>g s z k l)
   ∃B≥0,∀s∈Icc (0:ℝ) 1,∀y∈K,∀r∈Icc (0:ℝ) d,let z:=y+r • (eAxis 0+eAxis 1)
    (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l=1→|u s z-u s y|≤B*r^2) ∧
    (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l≠1→|u s z|≤B*r)

theorem the_true_wholly_or_partly_attained_mixed_rim_owns_its_signed_canonical_deformed_metric_and_its_entire_native_word_prices_on_one_and_the_same_physical_room
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (Y:Ω×C→M)(κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)(period:∀y,F (T,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):Nonempty (OriginalCountedSignedSharpRindlerRoom Qe adm A):=by
 classical
 obtain ⟨O,e,b,ψ,op,oc,sub,actual,good,rank⟩:=
   the_same_actual_wholly_or_partly_attained_double_normal_writer_has_a_smooth_unchanged_original_sharp_metric_for_every_parameter_and_its_exact_rank_one_corner_screen H adm Qe qa qb qψ Y κ η ep F fc id₀ act i A
 let P:=fun w:ℝ×Ω=>A.θ (F (w.1,A.θ.symm w.2))
 let vel:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 let g:=fun (s:ℝ)(z:E)(k l:Ix4)=>actualSharpEightValue
       (originalSharpSpacetimeBookEight k l (writtenOriginalSignedSharpBook A.g vel e b ψ (s,z)))
 let N:Opens E:=⟨O,op⟩
 let a:=Real.exp (κ*T)
 have ap:1<a:=Real.one_lt_exp_iff.mpr (mul_pos kp tp)
 have boost(p:Ω)(hp:p∈truePositiveNormalSquare η)(hp':(a*p.1,p.2/a)∈truePositiveNormalSquare η)(y:C):
     H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y):=by
   have inv:Real.exp (-(κ*T))*p.2=p.2/a:=by rw [Real.exp_neg,div_eq_mul_inv,mul_comm]
   have right:(Real.exp (κ*T)*p.1,Real.exp (-(κ*T))*p.2)∈truePositiveNormalSquare η:=by rw [inv];exact hp'
   have q:=act p hp T right y
   rw [period,inv] at q
   exact q.symm
 let S':Ω→E:=c30rTod5LiftArmScreen
 have sc:Continuous S':=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 have so:IsOpen (S' ⁻¹' O):=op.preimage sc
 obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (so.mem_nhds (show A.θ i∈S' ⁻¹' O from oc))
 let K:=S' '' Metric.closedBall (A.θ i) (r/2)
 let Z:=A.θ.source ∩ A.θ ⁻¹' Metric.ball (A.θ i) (r/2)
 have inc:K⊆N:=by
   rintro _ ⟨v,hv,rfl⟩;exact ball ((Metric.closedBall_subset_ball (half_lt_self rp)) hv)
 have kc:IsCompact K:=(isCompact_closedBall _ _).image sc
 have axes(z:E)(hz:z∈K):z 0=0∧z 1=0:=by obtain ⟨v,_,rfl⟩:=hz;simp [S',c30rTod5LiftArmScreen,eAxis]
 have phys(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(z:E)(hz:z∈O)(za:0<z 0)(zb:0<z 1):g s z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z:=
   funext (fun k=>funext (fun l=>(good s hs z hz k l).2 za zb))
 obtain ⟨w,wp,stay,price⟩:=the_same_actual_original_stationary_return_and_true_signed_deformed_tensor_pay_the_even_quadratic_and_odd_linear_prices_at_every_order_uniformly_in_the_whole_original_sharp_parameter H Qe Y κ η T a ep ap boost i A N sub g
   (fun s hs z hz k l=>(good s hs z hz k l).1) phys K kc inc axes
 exact ⟨⟨N,Z,K,w,vel,e,b,ψ,g,wp,A.θ.continuousOn.isOpen_inter_preimage A.θ.open_source Metric.isOpen_ball,⟨A.use A.center,Metric.mem_ball_self (half_pos rp)⟩,inter_subset_left,sub,kc,axes,
    (fun y hy=>⟨A.θ y,Metric.ball_subset_closedBall hy.2,rfl⟩),stay,actual,(fun s hs z hz k l=>(good s hs z hz k l).1),phys,rank,price⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_wholly_or_partly_attained_mixed_rim_owns_its_signed_canonical_deformed_metric_and_its_entire_native_word_prices_on_one_and_the_same_physical_room
