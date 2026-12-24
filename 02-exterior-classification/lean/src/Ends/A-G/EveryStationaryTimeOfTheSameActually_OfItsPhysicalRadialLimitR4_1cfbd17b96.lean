import C30RSeatEndsAllEightPhysicalNativeNearHorizonFieldsOfOneOriginalMaterialReferenceFollowItsActualStationaryMovingAngularJacobianAndFixedScaledTimeStep
import C30RSeatEndsTheActualStationaryIsometryOfTheOriginalSpacetimePreservesItsOwnDegenerateLimitTensorsInMovingAngularRoomsAtEveryTimeByAnExactPeriodicDilation
import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

private theorem scaled_in_room (x:E){δ w:ℝ}{O V:Set Ω}(wv:w≤δ)(h:V⊆O)
 (inRoom:x∈originalChargedGaussianWrittenRoom w V){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
 actualNHDilation t x∈originalChargedGaussianWrittenRoom δ O:=by
 obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads t x
 have rx:axisRead 1 x∈Ioo (-w) w:=inRoom.1
 have bound:|t*axisRead 1 x|<δ:=by
   rw [abs_mul,abs_of_pos ht.1]
   exact (((mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg (axisRead 1 x))).trans (le_of_eq (one_mul _))).trans_lt (abs_lt.mpr rx)).trans_le wv
 have pos:(actualSingleNullCollarRead (actualNHDilation t x)).2.2=(actualSingleNullCollarRead x).2.2:=Prod.ext aa bb
 refine ⟨?_,mem_univ _,?_⟩
 · change axisRead 1 (actualNHDilation t x)∈Ioo (-δ) δ
   rw [rr];exact abs_lt.mp bound
 · rw [pos];exact h inRoom.2.2

set_option maxHeartbeats 1800000 in
/-- Stationarity of the single original physical end acts on its eight
genuine fields, including h and both Maxwell observables. No isometry of
h, a limiting angular action, or a separate magnetic normalization is input. -/
theorem the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(T:ℝ)(ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
 (period:∃t>0,∀y∈c.val,F t y=y):
 letI:=ch;let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,(∀i,originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀(s:ℝ)(i k:↥c.val)(y:Ω),y∈Metric.ball (chartAt Ω i i) (A i).d→
 let e:=chartAt Ω i;let f:=chartAt Ω k;let σ:=fun q:Ω=>f (D.P.eval s (e.symm q))
 D.P.eval s (e.symm y)∈f.source→σ y∈Metric.ball (f k) (A k).d→
 let z:=chargedGaussianAngleInjection y;let z':=chargedGaussianAngleInjection (σ y);let B:=fderiv ℝ σ y
 ((A i).A.ellV z=(A k).A.ellV z' ∧ (A i).A.ψ z=(A k).A.ψ z') ∧
 (∀v,chargedTrueScreenH (A i).A z v=chargedTrueScreenH (A k).A z' (B v)) ∧
 (∀v w,chargedTrueScreenG (A i).A z v w=chargedTrueScreenG (A k).A z' (B v) (B w)) ∧
 ∀v w,(A i).A.ζ z*chargedTrueScreenArea v w=(A k).A.ζ z'*chargedTrueScreenArea (B v) (B w):=by
 classical
 letI :ChartedSpace Ω ↥c.val:=ch
 letI :IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns s i k y hy e f σ hs hk z z' B
 obtain ⟨_,_,account,_,_,_,_,_,ps,_,_,_,_,_,_,_,_,_,δ,dp,fly⟩:=model
 obtain ⟨t₀,t₀p,fix⟩:=period
 have periodP(x:↥c.val):D.P.eval t₀ x=x:=by
   have h(x:↥c.val):D.P.eval (orientedStationaryTime up t₀) x=x:=by
     apply Subtype.ext
     rw [account]
     have eq:orientedStationaryTime up (orientedStationaryTime up t₀)=t₀:=by cases up <;> simp [orientedStationaryTime]
     rw [eq];exact fix _ x.property
   cases up
   · have h':∀x:↥c.val,D.P.eval (-t₀) x=x:=by simpa [orientedStationaryTime] using h
     calc D.P.eval t₀ x = D.P.eval t₀ (D.P.eval (-t₀) x):=congrArg (D.P.eval t₀) (h' x).symm
          _=D.P.eval (t₀+-t₀) x:=(D.P.add _ _ x).symm
          _=x:=by simp [D.P.zero]
   · simpa [orientedStationaryTime] using h x
 let P:=D.P;let ψ:=fun v:ℝ=>H.flow.eval (orientedStationaryTime up v)
 have gs(v:ℝ):MDifferentiable STModel STModel (ψ v):=(H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by decide)
 have sm:ContMDiff (RModel.prod PC) PC ∞ (fun q:ℝ×↥c.val=>P.eval q.1 q.2):=ps
 have act(v:ℝ):ContMDiff PC PC ∞ (P.eval v):=sm.comp (contMDiff_const.prodMk contMDiff_id)
 have dir(v:ℝ):Q.flow.eval v=ψ v:=by cases up <;> rfl
 have qg:Q.g=H.g:=by cases up <;> rfl
 have qf:Q.F=H.F:=by cases up <;> rfl
 have reg(r:ℝ)(hr:r∈Ioo (-δ) δ)(w:ℝ×↥c.val)(v:ℝ):j r (w.1+v,P.eval v w.2)=ψ v (j r w):=(fly r hr w).2.1 v
 have phy(r:ℝ)(hr:r∈Ioo (-δ) δ)(w:ℝ×↥c.val)(v:ℝ)(a b:TVec (j r w)):
     H.g (ψ v (j r w)) (mfderiv STModel STModel (ψ v) (j r w) a) (mfderiv STModel STModel (ψ v) (j r w) b)=H.g (j r w) a b ∧
     H.F (ψ v (j r w)) (mfderiv STModel STModel (ψ v) (j r w) a) (mfderiv STModel STModel (ψ v) (j r w) b)=H.F (j r w) a b:=by
   have h:=(fly r hr w).2.2.2 v a b
   change Q.g (j r (w.1+v,P.eval v w.2)) (mfderiv STModel STModel (Q.flow.eval v) (j r w) a) (mfderiv STModel STModel (Q.flow.eval v) (j r w) b)=H.g (j r w) a b ∧
     Q.F (j r (w.1+v,P.eval v w.2)) (mfderiv STModel STModel (Q.flow.eval v) (j r w) a) (mfderiv STModel STModel (Q.flow.eval v) (j r w) b)=H.F (j r w) a b at h
   rw [qg,qf,dir,reg r hr w v] at h;exact h
 let a:ℝ:=min δ (min (A i).w (A k).w)/2
 have ac:(0<a ∧ a<δ ∧ a<(A i).w ∧ a<(A k).w):=by
   have h:=lt_min dp (lt_min (A i).positive.1 (A k).positive.1)
   have l:=min_le_left δ (min (A i).w (A k).w)
   have h₁:=(min_le_right δ (min (A i).w (A k).w)).trans (min_le_left _ _)
   have h₂:=(min_le_right δ (min (A i).w (A k).w)).trans (min_le_right _ _)
   dsimp only [a];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 let x:E:=a • eAxis 1+chargedGaussianAngleInjection y
 let φ:=fun q:E=>originalGaussianMovingArmChange 0 s P.eval i k q+eAxis 0
 have co:actualSingleNullCollarRead x=(a,0,y):=by ext <;> simp [x,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have ang:chargedGaussianAngleProjection x=y:=congrArg (fun w:ℝ×(ℝ×Ω)=>w.2.2) co
 have xx:axisRead 1 x=a:=congrArg Prod.fst co
 obtain ⟨fstR,sndR,angR⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position 0 s P.eval i k x
 have yy:chargedGaussianAngleProjection (φ x)=σ y:=by
   have raw:((originalGaussianMovingArmChange 0 s P.eval i k x) 2,(originalGaussianMovingArmChange 0 s P.eval i k x) 3)=σ y:=angR.trans (congrArg σ ang)
   change ((originalGaussianMovingArmChange 0 s P.eval i k x+eAxis 0) 2,(originalGaussianMovingArmChange 0 s P.eval i k x+eAxis 0) 3)=_
   simpa [eAxis] using raw
 have xr:axisRead 1 (φ x)=a:=by
   have raw:(originalGaussianMovingArmChange 0 s P.eval i k x) 1=x 1:=by simpa only [zero_mul,Real.exp_zero,div_one] using sndR
   change (originalGaussianMovingArmChange 0 s P.eval i k x+eAxis 0) 1=a;simpa [eAxis] using raw.trans xx
 have xi:x∈originalChargedGaussianWrittenRoom (A i).w (Metric.ball (e i) (A i).d):=by
   refine ⟨?_,mem_univ _,?_⟩
   · change axisRead 1 x∈Ioo (-(A i).w) (A i).w
     rw [xx];exact ⟨(neg_lt_zero.mpr (A i).positive.1).trans ac.1,ac.2.2.1⟩
   · change chargedGaussianAngleProjection x∈Metric.ball (e i) (A i).d
     rw [ang];exact hy
 have xk:φ x∈originalChargedGaussianWrittenRoom (A k).w (Metric.ball (f k) (A k).d):=by
   refine ⟨?_,mem_univ _,?_⟩
   · change axisRead 1 (φ x)∈Ioo (-(A k).w) (A k).w
     rw [xr];exact ⟨(neg_lt_zero.mpr (A k).positive.1).trans ac.1,ac.2.2.2⟩
   · change chargedGaussianAngleProjection (φ x)∈Metric.ball (f k) (A k).d
     rw [yy];exact hk
 have ht:chargedGaussianAngleProjection x∈e.target:=ang.symm ▸ (A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have hh:P.eval s (e.symm (chargedGaussianAngleProjection x))∈f.source:=ang.symm ▸ hs
 have hr:axisRead 1 x∈Ioo (-δ) δ:=xx.symm ▸ ⟨(neg_lt_zero.mpr dp).trans ac.1,ac.2.1⟩
 have smooth(l:↥c.val)(q:E)(hq:q∈originalChargedGaussianWrittenRoom (A l).w (Metric.ball (chartAt Ω l l) (A l).d))(η:ℝ)(he:η∈Ioo (0:ℝ) 1):
   MDifferentiableAt NativeSpaceTimeModel STModel (originalChargedGaussianAngularWriter j l) (actualNHDilation η q):=
   ((A l).physical _ (scaled_in_room q (A l).width (fun _ h=>(A l).ball (Metric.ball_subset_closedBall h)) hq he)).1.mdifferentiableAt (by simp)
 have gm:=every_fixed_stationary_angular_motion_preserves_the_true_dilated_original_tensor_in_its_actual_moving_angle_room j H.g P t₀ s δ t₀p periodP sm ψ gs reg (fun r hr w v a b=>(phy r hr w v a b).1) i k x (A i).A.metric (A k).A.metric ht hh hr (smooth i _ xi) (smooth k _ xk)
   (fun ε ep ez l m=>(((A i).jet ε ep ez x xi).1 l m).first.value) (fun ε ep ez l m=>(((A k).jet ε ep ez (φ x) xk).1 l m).first.value)
 have fm:=every_fixed_stationary_angular_motion_preserves_the_true_dilated_original_tensor_in_its_actual_moving_angle_room j H.F P t₀ s δ t₀p periodP sm ψ gs reg (fun r hr w v a b=>(phy r hr w v a b).2) i k x (A i).A.field (A k).A.field ht hh hr (smooth i _ xi) (smooth k _ xk)
   (fun ε ep ez l m=>(((A i).jet ε ep ez x xi).2 l m).value) (fun ε ep ez l m=>(((A k).jet ε ep ez (φ x) xk).2 l m).value)
 have result:=the_full_stationary_jacobian_of_the_same_zero_gravity_material_reference_preserves_its_eight_actual_angular_coefficients_at_the_two_genuine_readings (A i).A (A k).A P s (act s) i k x (xx.trans_ne ac.1.ne') ht hh gm fm
 have oi:=owns i x;have ok:=owns k (φ x)
 dsimp only at result oi ok
 rw [ang] at oi;rw [yy] at ok
 rw [show (fun w:Ω=>chartAt Ω k (P.eval s ((chartAt Ω i).symm w)))=σ from rfl,ang] at result
 change (A i).A.ellV x=(A k).A.ellV (φ x) ∧ (A i).A.ψ x=(A k).A.ψ (φ x) ∧
   (∀v,chargedTrueScreenH (A i).A x v=chargedTrueScreenH (A k).A (φ x) (B v)) ∧
   (∀v w,chargedTrueScreenG (A i).A x v w=chargedTrueScreenG (A k).A (φ x) (B v) (B w)) ∧
   ∀v w,(A i).A.ζ x*chargedTrueScreenArea v w=(A k).A.ζ (φ x)*chargedTrueScreenArea (B v) (B w) at result
 rcases oi with ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
 rcases ok with ⟨k1,k2,k3,k4,k5,k6,k7,k8⟩
 unfold chargedTrueScreenH chargedTrueScreenG at result ⊢
 simp only [i1,i2,i3,i4,i5,i6,i7,i8,k1,k2,k3,k4,k5,k6,k7,k8] at result
 exact ⟨⟨result.1,result.2.1⟩,result.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields
