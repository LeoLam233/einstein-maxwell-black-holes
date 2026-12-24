import C30RTod6OneTrueMarkedPositiveGravityEndPaysAnActualCompactnessBookEntryIncludingItsOwnSignedLimitGraphAndOriginalMeasureAtEveryPhysicalParameter
import C30RTod6TheOnePuncturedLimitOfActualSpacelikeMeridiansHasItsOwnSmoothRegularHalfGraphAtTheSameAngleOnACommonIntervalBeforeAnySeamReflection
import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius
import C30RTod6TheActualPositiveOriginalObserverSamplesAndTheirThreeMeasuredMovingFirstJetsReallyRegisterOnTheClosedEndpointMaterialCoverWithoutAnyOutsidePhysicalParameter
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
/-- A true half limit performed in one physical book supplies both missing
links used when registering the original comparison observers: agreement
on an entire neighbourhood, and the strict radial Jacobian there. -/
theorem c30rTod6_the_actual_spacelike_unfilled_angular_meridian_selects_its_own_genuine_signed_half_book_and_all_true_positive_cut_germs_with_their_radial_derivatives_before_any_observer_is_chosen
 (Q H:ℝ→Cov2)(U₀:Opens E)(z:V)(μ ν:ℝ)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H U₀ z μ ν)
 (d B m:ℝ)(pd:0<d)(bp:0≤B)(pm:0<m)(L:NNReal)(c:ℝ)(ic:c∈I₀)(tb fb gb ab:ℝ)
 (tp:0≤tb)(fp:0≤fb)(gp:0≤gb)(ap:0≤ab):
 let c₄:=c30rTod5CanonicalTravelSlots
 let k:=1-Real.exp (-2*B)
 let K:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(b:ℝ),0<b ∧ b<d ∧ A.d<b ∧
 c30rTod6MeasuredClosedPhysicalChart Q H μ ν U₀ W ∧ A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧
 A.c=c ∧ A.z=z ∧ A.boost=tb ∧ A.factor=fb ∧ A.gravity=gb ∧ A.spin=ab ∧
 ∀W₁:Opens E,c30rTod6MeasuredClosedPhysicalChart Q H μ ν U₀ W₁→
 ∀(s:ℕ→ℝ)(s₀:ℝ),Tendsto s atTop (𝓝 s₀)→s₀∈I₀→(∀ᶠ j in atTop,s j∈I₀)→
 ∀(O:Set Ω),IsOpen O→∀δ:ℝ,0<δ→∀(t:ℕ→P→ℝ)(w:P→ℝ),
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let X:=fun p:P=>p.1*Real.cosh (w p)
 let Wr:=fun p:P=>p.1*Real.sinh (w p)
 let Z:=fun (a:P→ℝ)(p:P)=>c₄.symm (p.1*Real.sinh (a p),p.1*Real.cosh (a p),p.2)
 let Vleg:=fun (a:P→ℝ)(p:P)=>c₄.symm (Real.sinh (a p)+p.1*Real.cosh (a p)*deriv (fun z=>a (z,p.2)) p.1,
                Real.cosh (a p)+p.1*Real.sinh (a p)*deriv (fun z=>a (z,p.2)) p.1,(0:Ω))
 ContDiffOn ℝ ∞ w U→
 (∀p∈U,Tendsto (fun n=>t n p) atTop (𝓝 (w p)) ∧
  Tendsto (fun n=>deriv (fun z=>t n (z,p.2)) p.1) atTop (𝓝 (deriv (fun z=>w (z,p.2)) p.1)))→
 (∀p∈U,∀ᶠ n in atTop,|t n p|≤B ∧ 0≤chartB (K (s n)) (Z (t n) p) (Vleg (t n) p) (Vleg (t n) p))→
 (∀p∈U,Z w p∈W₁)→
 let Upos:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 let Db:=ball z b∩actualGraphFaceHalf
 let Y:=c30rTod6ActualRegularAngularPoint
 let C₃:=c30rTod6TrueRegularSpatialFoot
 let R:=(fun q:P=>(q.1*Real.cosh (w q),q.2))
 let Tw:=(fun q:P=>q.1*Real.sinh (w q))
 MapsTo C₃ Db Upos→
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
  ((fun q:P=>e.b (Y q))∘R)=ᶠ[𝓝 p]Tw ∧ 0<deriv (fun l:ℝ=>l*Real.cosh (w (l,p.2))) p.1:=by
 intro c₄ k K
 have kn:0≤k:=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [bp]))
 have kt:k<1:=sub_lt_self _ (Real.exp_pos _)
 obtain ⟨W,A,here,set,AG,AU,ac,az,_,_,bt,bf,bg,ba,b,bp',bd,ab',graphs⟩:=
   geom d k m pd kn kt pm L c ic tb fb gb ab tp fp gp ap
 refine ⟨W,A,b,bp',bd,ab',set,AG,AU,ac,az,bt,bf,bg,ba,?_⟩
 intro W₁ firstRoom s s₀ sc hs sn O Oo δ dp t w U X T Z Vleg ws conv sq inside Upos Db Y C₃ R Tw inc
 let τ:=c30rTod6ClosedPhysicalClock
 let β:=c30rTod6LiftAClosedPhysicalParameter
 obtain ⟨_,_,back,right⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 have identity:τ (β s₀)=s₀:=right s₀ hs
 have seq: Tendsto (fun j=>β (s j)) atTop (𝓝 (β s₀)):=back.continuousAt.tendsto.comp sc
 have joint(p:P)(hp:p∈U)(i j:Ix4):ContinuousAt (fun q:ℝ×E=>K (τ q.1) q.2 i j) (β s₀,Z w p):=
   ((firstRoom.2.1 i j).contDiffAt ((W₁.isOpen.preimage continuous_snd).mem_nhds (inside p hp))).continuousAt
 have sqLift(p:P)(hp:p∈U):∀ᶠ j in atTop,|t j p|≤B ∧ 0≤chartB (K (τ (β (s j)))) (Z (t j) p) (Vleg (t j) p) (Vleg (t j) p):=by
   filter_upwards [sq p hp,sn] with j obs sj
   rw [show τ (β (s j))=s j from right _ sj];exact obs
 have e₀:c₄.symm (1,0,0)=eAxis 0:=by
   apply PiLp.ext;intro i;fin_cases i <;> rfl
 have time(p:P)(hp:p∈U):chartB (K (τ (β s₀))) (Z w p) (c₄.symm (1,0,0)) (c₄.symm (1,0,0))<0:=by
   rw [identity,e₀,chartB_eval]
   simpa [eAxis] using (show K s₀ (Z w p) 0 0<0 from ((firstRoom.2.2 s₀ hs).2 _ (inside p hp)).2.1)
 obtain ⟨inv,v,ic,vc,read,pos⟩:=c30rTod6_one_punctured_comparison_limit_of_genuine_finite_regional_fillings_already_produces_a_single_smooth_regular_half_graph_at_every_angle_before_reflection c₄ (fun t=>K (τ t)) (fun j=>β (s j)) (β s₀) seq O Oo δ B dp bp t w ws conv sqLift joint time
 refine ⟨inv,v,ic,vc,read,?_⟩
 intro h j pn n bounds gauge
 have qs:ContDiff ℝ ∞ C₃:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader
 have sm:ContDiffOn ℝ ∞ h Db:=vc.comp qs.contDiffOn inc
 have price(x:V)(hx:x∈Db):‖fderiv ℝ h x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (K s₀) pn (j x) ∧ |h x|≤k*x 0:=
   ⟨(bounds x hx).1,(bounds x hx).2,(read _ (inc hx)).2.2.2.1⟩
 obtain ⟨e,es,eq,zero⟩:=graphs s₀ hs h sm price gauge
 refine ⟨e,es,eq,zero,?_⟩
 intro p pu pr
 have uo:IsOpen U:=isOpen_Ioo.prod Oo
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have wt:ContinuousAt w p:=(ws.contDiffAt (uo.mem_nhds pu)).continuousAt
 have rc:ContinuousAt R p:=(continuousAt_fst.mul (Real.continuous_cosh.continuousAt.comp wt)).prodMk continuousAt_snd
 have yc:Continuous Y:=((continuous_fst.smul continuous_const).add ((continuous_fst.comp continuous_snd).smul continuous_const)).add ((continuous_snd.comp continuous_snd).smul continuous_const)
 have nod:∀q:P,C₃ (Y q)=q:=by
   intro q
   change ((c30rTod6ActualRegularAngularPoint q) 0,(c30rTod6ActualRegularAngularPoint q) 1,(c30rTod6ActualRegularAngularPoint q) 2)=q
   ext <;> simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]
 refine ⟨?_,pos _ pu⟩
 filter_upwards [uo.mem_nhds pu,(yc.continuousAt.comp rc).tendsto.eventually ((isOpen_ball.inter po).mem_nhds pr)] with q uq rq
 have ir:R q∈Upos:=by
   have hq:C₃ (Y (R q))∈Upos:=inc rq
   rwa [nod] at hq
 have line:=read (R q) ir
 have same:q.1=inv (R q):=line.2.2.2.2 q.1 uq.1 rfl
 have rxy:(inv (R q),(R q).2)=q:=Prod.ext same.symm rfl
 change e.b (Y (R q))=Tw q
 calc
  _=v (C₃ (Y (R q))):=eq rq
  _=v (R q):=by rw [nod]
  _=Tw q:=by change _=(fun q:P=>q.1*Real.sinh (w q)) q;exact line.2.2.1.trans (congrArg Tw rxy)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_spacelike_unfilled_angular_meridian_selects_its_own_genuine_signed_half_book_and_all_true_positive_cut_germs_with_their_radial_derivatives_before_any_observer_is_chosen
