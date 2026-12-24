import C30RTod6EveryGeometricallyMeasuredPuncturedMeridianSelectsTheRealHalfOfItsOwnOriginalFiniteEndBookAndAllItsTruePositiveComparisonGermsWithTheirRadialJacobians
import C30RTod6TheOriginalHyperbolicEventsOfEveryBoundedUnfilledMeridianFitActualOpenAngularAndRadialRoomsBeforeItsPositiveComparisonBookIsChosen
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
local notation "I₀" => Icc (0:ℝ) 1
local notation "P" => (ℝ×Ω)
local notation "R4" => (ℝ×ℝ×Ω)

def c30rTod6OneTrueLimitAndItsOwnSignedBookOnThePhysicalAngularHalfCollar (K:ℝ→Cov2)(s₀:ℝ)(w:P→ℝ)(O:Set Ω)(δ k m:ℝ)(L:NNReal)(z:V)(b:ℝ)(A:C30RTod6OneClosedPhysicalRimRoom):Prop:=
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let X:=fun p:P=>p.1*Real.cosh (w p)
 let Upos:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 let Db:=ball z b∩actualGraphFaceHalf
 let Y:=c30rTod6ActualRegularAngularPoint
 let C₃:=c30rTod6TrueRegularSpatialFoot
 let R:=(fun q:P=>(q.1*Real.cosh (w q),q.2))
 let Tw:=(fun q:P=>q.1*Real.sinh (w q))
 ∃(inv v:P→ℝ),ContDiffOn ℝ ∞ inv Upos ∧ ContDiffOn ℝ ∞ v Upos ∧
  (∀p∈Upos,(inv p,p.2)∈U ∧ X (inv p,p.2)=p.1 ∧ v p=Tw (inv p,p.2) ∧
    |v p|≤k*p.1 ∧ (∀ (r₁ : ℝ), r₁ ∈ Ioo (0:ℝ) δ → (X (r₁,p.2) = p.1) → (r₁ = inv p))) ∧
 let h:=v∘C₃
 let j:=actualGraphTiltedRepackImmersion h
 let pn:=actualGraphVerticalPhysicalSlope h
 let n:=fun x=>stationaryGraphNormalCoord (K s₀) pn (j x)
 (∀x∈Db,‖fderiv ℝ h x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (K s₀) pn (j x))→
 (∀x∈Db,(∀u,chartB (K s₀) (j x) (n x) (fderiv ℝ j x u)=0) ∧ actualGraphImmersionMaximalGauge (K s₀) j n x=0)→
 ∃e:A.RealHalf,e.s=s₀ ∧ EqOn e.b h Db ∧ (∀q:V,q 0=0→e.b q=0) ∧ ∀p∈U,Y (R p)∈Db→
  ((fun q:P=>e.b (Y q))∘R)=ᶠ[𝓝 p]Tw ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (w (l,p.2))) p.1

/-- The time axis is the actual stationary positive-end writer's axis. The
regular neighbourhood is sourced from this same geometry twice: first
for the hyperbolic events, then for the positive solution after its genuine
radius/angle subdomains have been chosen. Nothing about the subsampling,
slope price, or angle pages of a different filling is substituted. -/
theorem c30rTod6_the_actual_punctured_fillings_in_their_single_physical_end_own_both_regular_and_hyperbolic_subdomains_and_the_true_signed_height_and_radial_jacobian_of_the_same_limiting_event_germs
 (Q H:ℝ→Cov2)(U₀:Opens E)(y:Ω)(O:Opens Ω)(yo:y∈O)(μ ν:ℝ)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H U₀
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (dmax cap B m:ℝ)(dp:0<dmax)(cp:0<cap)(bp:0≤B)(pm:0<m)(L:NNReal)(c:ℝ)(ic:c∈I₀)
 (tb fb gb ab:ℝ)(tp:0≤tb)(fp:0≤fb)(gp:0≤gb)(ap:0≤ab):
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let k:=1-Real.exp (-2*B)
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(O₁:Opens Ω)(δ b:ℝ),
 y∈O₁ ∧ (O₁:Set Ω)⊆O ∧ 0<δ ∧ δ<cap ∧ 0<b ∧ b<dmax ∧ A.d<b ∧
 c30rTod6MeasuredClosedPhysicalChart Q H μ ν U₀ W ∧ A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧
 A.c=c ∧ A.z=z ∧ A.boost=tb ∧ A.factor=fb ∧ A.gravity=gb ∧ A.spin=ab ∧
 ∀(s:ℕ→ℝ)(s₀:ℝ),Tendsto s atTop (𝓝 s₀)→s₀∈I₀→(∀ᶠ j in atTop,s j∈I₀)→
 ∀(t:ℕ→P→ℝ)(w:P→ℝ),
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let Z:=fun (u:P→ℝ)(p:P)=>c30rTod6ActualBoostedMeridianRead (u p) p
 let Vleg:=fun (f:P→ℝ)(p:P)=>c30rTod5CanonicalTravelSlots.symm
    (Real.sinh (f p)+p.1*Real.cosh (f p)*deriv (fun r=>f (r,p.2)) p.1,
     Real.cosh (f p)+p.1*Real.sinh (f p)*deriv (fun r=>f (r,p.2)) p.1,(0:Ω))
 ContDiffOn ℝ ∞ w U→
 (∀p∈U,Tendsto (fun n=>t n p) atTop (𝓝 (w p)) ∧
    Tendsto (fun j=>deriv (fun r=>t j (r,p.2)) p.1) atTop (𝓝 (deriv (fun r=>w (r,p.2)) p.1)))→
 (∀p∈U,∀ᶠ j in atTop,|t j p|≤B ∧ 0≤chartB (K (s j)) (Z (t j) p) (Vleg (t j) p) (Vleg (t j) p))→
 c30rTod6OneTrueLimitAndItsOwnSignedBookOnThePhysicalAngularHalfCollar K s₀ w O₁ δ k m L z b A:=by
 intro z k K
 have kn:0≤k:=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [bp]))
 have kt:k<1:=sub_lt_self _ (Real.exp_pos _)
 obtain ⟨W₁,A₁,center,firstRoom,_⟩:=
   geom dmax k m dp kn kt pm L c ic tb fb gb ab tp fp gp ap
 obtain ⟨O₁,δ,here,sub,δp,δc,tube,d,pd,dlt,foot⟩:=
   c30rTod6_one_bounded_physical_boost_and_one_original_open_signed_room_give_both_the_punctured_angular_domain_and_the_eventual_regular_ball_without_a_domain_matching_hypothesis W₁ y O yo B cap dmax cp dp center
 obtain ⟨W,A,b,pb,bd,roomWidth,secondRoom,AG,AU,AC,AZ,at_,af,ag,aa,run⟩:=
   c30rTod6_the_actual_spacelike_unfilled_angular_meridian_selects_its_own_genuine_signed_half_book_and_all_true_positive_cut_germs_with_their_radial_derivatives_before_any_observer_is_chosen Q H U₀ z μ ν geom d B m pd bp pm L c ic tb fb gb ab tp fp gp ap
 refine ⟨W,A,O₁,δ,b,here,sub,δp,δc,pb,bd.trans dlt,roomWidth,secondRoom,AG,AU,AC,AZ,at_,af,ag,aa,?_⟩
 intro s s₀ sc hs sn t w U Z Vleg smooth conv measurable
 let D:Set P:=Ioo (0:ℝ) δ×ˢ(O₁:Set Ω)
 have shrink:D⊆U:=fun p hp=>⟨⟨hp.1.1,hp.1.2.trans δc⟩,sub hp.2⟩
 have inW(p:P)(hp:p∈D):c30rTod6ActualBoostedMeridianRead (w p) p∈W₁:=by
   have wb:|w p|≤B:=le_of_tendsto (conv p (shrink hp)).1.abs ((measurable p (shrink hp)).mono (fun j hj=>hj.1))
   exact tube p.1 hp.1 p.2 hp.2 (w p) wb
 exact run W₁ firstRoom s s₀ sc hs sn O₁ O₁.isOpen δ δp t w (smooth.mono shrink)
  (fun p hp=>conv p (shrink hp)) (fun p hp=>measurable p (shrink hp)) inW (foot b bd.le)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_punctured_fillings_in_their_single_physical_end_own_both_regular_and_hyperbolic_subdomains_and_the_true_signed_height_and_radial_jacobian_of_the_same_limiting_event_germs
