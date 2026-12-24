import C30RTod6EveryOriginalSignedPositiveEndSectorOfTheExistingUncutSectionProducesItsOwnRegularOddGraphInTheActualUnscaledSpacetimeChartWithItsGenuineLogRadiusR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1
universe uT
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "R0" => (ℝ×Ω)
def C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(κ μ ν σ:ℝ)(y:Ω)(ψ:C30RBase H→ℝ)(B:ℝ):Prop:=
 let G:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 let K:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (G s)
 let Yp:=c30rTod6ActualRegularAngularPoint
 let z:=Yp (0,y)
 ∃(raw W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(small:Opens Ω)(r b rad:ℝ)(v ρ w:R0→ℝ)(e₀:A.RealHalf),
 let signed:=actualGraphOddExtension e₀.b
 let Vr:Set R0:=Ioo (0:ℝ) r×ˢ(small:Set Ω)
 let Up:Set R0:=Ioo (0:ℝ) (r/2)×ˢ(small:Set Ω)
 let clock:=fun a:R0=>κ*v a
 let R:=c30rTod6MovingTrueRindlerSpace clock
 let q:=fun a:R0=>e.symm (-Real.log a.1,act.eval (-v a) (k.symm a.2))
 y∈small ∧ 0<r ∧ 0<b ∧ 0<rad ∧
 c30rTod6MeasuredClosedPhysicalChart G (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) μ ν raw W ∧
 A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧ A.z=z ∧ e₀.s=0 ∧
 ContDiffOn ℝ ∞ signed (ball z rad) ∧
 (∀x∈ball z rad,actualGraphTiltedWrittenJetResidual
  (fun i:Ix3=>actualGraphVerticalFrozenJetFlux (K 0) i.succ) (actualGraphVerticalOriginalLowerSource (K 0))
  (actualGraphFullJetDisplay signed x) (graphCoreHessian signed x)=0) ∧
 (∀x:V,x 0=0→signed x=0) ∧
 (∀x∈closedBall z (A.d/2),A.m≤actualGraphNativeFullJetPressure (K 0) (actualGraphFullJetDisplay signed x)) ∧
 ContDiffOn ℝ ∞ ρ Up ∧ ContDiffOn ℝ ∞ w Up ∧
 (∀p∈Up,(ρ p,p.2)∈Vr ∧ ρ p*Real.cosh (clock (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (clock (ρ p,p.2))) ∧
 EqOn signed (w∘c30rTod6TrueRegularSpatialFoot) (ball z b∩actualGraphFaceHalf) ∧
 (∀p∈Vr, q p∈e.source ∧ e (q p)=(-Real.log p.1,act.eval (-v p) (k.symm p.2)) ∧ p.2∈k.target ∧ σ*v p=ψ (q p) ∧
  c30rTod6PhysicalNullRelabel μ ν (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (R p)))∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
  X (c30rTod6PhysicalNullRelabel μ ν (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (R p))))=
    (N.product (ψ (q p),q p)).val ∧
  (Yp (R p)∈ball z b∩actualGraphFaceHalf →
    signed (Yp (R p))=p.1*Real.sinh (clock p) ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (clock (l,p.2))) p.1)) ∧
 ∃(S₀:Opens Ω)(d:ℝ),y∈S₀ ∧ (S₀:Set Ω)⊆small ∧ 0<d ∧ d≤r ∧
 ∀p∈Ioo (0:ℝ) d×ˢ(S₀:Set Ω), |v p|≤B ∧ Yp (R p)∈ball z b∩actualGraphFaceHalf ∧
   signed (Yp (R p))=p.1*Real.sinh (clock p) ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (clock (l,p.2))) p.1
/-- Shrink inside the open original regular ball using a bound for the
actual final section along the entire marked deep end.  The original
radial variable, the physical angle, and the signed height are unchanged. -/
theorem c30rTod6_the_true_signed_finite_unscaled_room_of_the_existing_uncut_section_has_one_complete_punctured_product_on_which_its_original_meridian_is_bounded_and_its_radial_derivative_is_positive
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(κ μ ν σ:ℝ)(y:Ω)(ψ:C30RBase H→ℝ)(bd B:ℝ)
 (unit:σ^2=1)(height:∀q∈e.source,bd≤(e q).1→|ψ q|≤B)
 (same:C30RTod6TheTrueUnscaledPositiveSignedRoomReadsItsOwnUncutSection Qe N e k act X g κ μ ν σ y ψ):
 C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k act X g κ μ ν σ y ψ B:=by
 classical
 dsimp only [C30RTod6TheTrueUnscaledPositiveSignedRoomReadsItsOwnUncutSection] at same
 obtain ⟨raw,W,A,S,r,b,rad,v,ρ,w,half,ys,rp,bp,radp,room,Ag,Au,Az,s₀,sm,pde,trace,res,ρC,wC,inv,eqOn,mer⟩:=same
 refine ⟨raw,W,A,S,r,b,rad,v,ρ,w,half,ys,rp,bp,radp,room,Ag,Au,Az,s₀,sm,pde,trace,res,ρC,wC,inv,eqOn,mer,?_⟩
 let Yp:=c30rTod6ActualRegularAngularPoint
 let z:=Yp (0,y)
 have cy:Continuous Yp:=by
    change Continuous (fun p:R0=>p.1•endUnitAxis 0+p.2.1•endUnitAxis 1+p.2.2•endUnitAxis 2)
    fun_prop
 have pre: (0,y)∈Yp ⁻¹' ball z b:=show dist z z<b by simpa only [dist_self] using bp
 obtain ⟨s,sp,ins⟩:=Metric.isOpen_iff.mp (isOpen_ball.preimage cy) _ pre
 let S₀:Opens Ω:=S⊓⟨ball y s,isOpen_ball⟩
 have sourcePrice:ContinuousOn (fun t:ℝ=>Real.cosh (κ*t)) (Icc (-B) B):=(Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
 obtain ⟨C,cprice⟩:=isCompact_Icc.bddAbove_image sourcePrice
 let A₀:=max 1 C
 have ap:0<A₀:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 let d:=min r (min (Real.exp (-bd)) (s/A₀))
 have dp:0<d:=lt_min rp (lt_min (Real.exp_pos _) (div_pos sp ap))
 refine ⟨S₀,d,⟨ys,mem_ball_self sp⟩,(fun _ h=>h.1),dp,min_le_left _ _,?_⟩
 intro p hp
 have hd:p.1<d:=hp.1.2
 have hρ:=hp.1.1
 have inside:p∈Ioo (0:ℝ) r×ˢ(S:Set Ω):=⟨⟨hρ,hd.trans_le (min_le_left _ _)⟩,hp.2.1⟩
 let q:=e.symm (-Real.log p.1,act.eval (-v p) (k.symm p.2))
 obtain ⟨qs,qr,ka,read,realW,event,last⟩:=mer p inside
 have t:p.1<Real.exp (-bd):=hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have log:Real.log p.1 < -bd:=(Real.log_lt_iff_lt_exp hρ).mpr t
 have deep:bd≤(e q).1:=by rw [qr];change bd ≤ -Real.log p.1;linarith only [log]
 have val:=height q qs deep
 have absσ:|σ|=1:=by rcases sq_eq_one_iff.mp unit with h|h <;> rw [h] <;> norm_num
 rw [←read,abs_mul,absσ,one_mul] at val
 have vp:v p∈Icc (-B) B:=abs_le.mp val
 have upper:Real.cosh (κ*v p)≤A₀:=(cprice (mem_image_of_mem _ vp)).trans (le_max_right _ _)
 let rr:=p.1*Real.cosh (κ*v p)
 have rrPos:0<rr:=mul_pos hρ (Real.cosh_pos _)
 have rrLt:rr<s:=calc
   rr≤p.1*A₀:=mul_le_mul_of_nonneg_left upper hρ.le
   _<s:=(lt_div_iff₀ ap).mp (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
 have bb:(rr,p.2)∈ball ((0:ℝ),y) s:=by
    change max (dist rr (0:ℝ)) (dist p.2 y)<s
    exact max_lt (by simpa only [Real.dist_eq,sub_zero,abs_of_pos rrPos] using rrLt) hp.2.2
 have positive:Yp (rr,p.2)∈actualGraphFaceHalf:=by
    change 0<(c30rTod6ActualRegularAngularPoint (rr,p.2)) 0
    simpa [c30rTod6ActualRegularAngularPoint,endUnitAxis] using rrPos
 have both:Yp (rr,p.2)∈ball z b∩actualGraphFaceHalf:=⟨ins bb,positive⟩
 exact ⟨val,both,last both⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_signed_finite_unscaled_room_of_the_existing_uncut_section_has_one_complete_punctured_product_on_which_its_original_meridian_is_bounded_and_its_radial_derivative_is_positive
