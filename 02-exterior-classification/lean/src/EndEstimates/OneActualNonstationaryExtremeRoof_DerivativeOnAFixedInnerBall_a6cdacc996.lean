import C30RTod6TheGenuineTemporalReserveOnOneCompactEventBoxPaysTheFullNonstationarySymbolAndEveryActualJetPriceOnOneTrueConvexSmallSlopeChamber
import C30RTod6TheOriginalNonstationaryCurrentAndItsPhysicalTimeForceOwnAUniformInitialHolderHessianOnTheirTrueSmallSlopeJetChamber
import C30RTod6TheActualNonstationaryFamilyHasUniformEstimatesForEveryFixedSpatialOrderOnEveryPrescribedCompactSubsetOfItsSamePhysicalBuffer
import C30RTod6OneFixedPhysicalCutoffTurnsTheTrueLocalUniformJetsAndSubcriticalHeightIntoAllInteriorDerivativeRatesOfTheVerySameGraph
import C30RTod5TheSameFullGraphJetHasItsOwnDerivativeBoundFromItsOriginalNineHessianSlotsR2
namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet

private theorem trueSlopeNormMV (u:V→ℝ)(x:V)(t:ℝ)(tp:0≤t)
 (h:∀i:Ix3,|fderiv ℝ u x (endUnitAxis i)|≤t):
 ‖(actualGraphFullJetDisplay u x).2.2‖≤3*t ∧ ‖fderiv ℝ u x‖≤3*t:=by
 let p:V:=(actualGraphFullJetDisplay u x).2.2
 have pay(i:Ix3):|p i|≤t:=by
   change |fderiv ℝ u x ((EuclideanSpace.basisFun Ix3 ℝ) i)|≤t
   rw [←endUnitAxis_basis]; exact h i
 constructor
 · change ‖p‖≤_
   calc
     ‖p‖ = ‖∑i:Ix3,p i • endUnitAxis i‖:=congrArg norm (sum_smul_endUnitAxis p).symm
     _ ≤ ∑i:Ix3,‖p i • endUnitAxis i‖:=norm_sum_le _ _
     _ ≤ ∑_i:Ix3,t:=by
       refine Finset.sum_le_sum (fun i _=>?_);simp only [norm_smul,Real.norm_eq_abs,horizon_appendix_endUnitAxis_norm,mul_one];exact pay i
     _=3*t:=by simp
 · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v=>?_ )
   have expand:fderiv ℝ u x v=∑i:Ix3,v i*fderiv ℝ u x (endUnitAxis i):=by
     conv_lhs => rw [←sum_smul_endUnitAxis v]
     simp only [map_sum,map_smul,smul_eq_mul]
   rw [Real.norm_eq_abs,expand]
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   calc
     _ ≤ ∑_i:Ix3,‖v‖*t:=by
       refine Finset.sum_le_sum (fun i _=>?_);rw [abs_mul]
       exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (h i) (abs_nonneg _) (norm_nonneg _)
     _ = _ := by simp <;> ring

set_option maxHeartbeats 0 in
/-- The full graph equation keeps its genuine time source.  Every fixed
height power below one recovers that same range at every prescribed
spatial derivative on one smaller ball independent of the derivative. -/
theorem c30rTod6_the_original_extreme_nonlinear_roof_with_its_own_time_source_and_ambient_metric_jets_pays_each_derivative_at_every_strictly_subcritical_rate
 (g:ℝ→Cov2)(u:ℝ→V→ℝ)(W:Opens E)(K:Set E)(p:V)(r θ α D m ℓ ν A A₁:ℝ)
 (Kc:IsCompact K)(Kv:Convex ℝ K)(KW:K⊆W)(rp:0<r)(θp:0<θ)(ap:0<α)(a1:α<1)
 (Dp:0≤D)(mp:0<m)(lp:0<ℓ)(np:0<ν)(Ap:0≤A)(A₁p:0≤A₁)
 (fields:∀ε∈Ioo (0:ℝ) θ,
    (∀z∈W,(g ε z).det≤ -ν ∧ (g ε z).transpose=g ε z ∧ ℓ≤graphActualClockSquare (g ε) (axisRead 0) z ∧
      ‖(g ε z)⁻¹‖≤A₁ ∧ g ε z 0 0<0 ∧ ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (g ε z) v w=graphMinkowskiPair (L v) (L w)) ∧
    (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g ε z i j) W) ∧
    (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,‖iteratedFDeriv ℝ n (fun w=>g ε w i j) z‖≤A) ∧
    ContDiffOn ℝ ∞ (u ε) (ball p r) ∧
    (∀x∈ball p r,let j:=actualGraphFullJetDisplay (u ε) x
      actualGraphNativeFullJetEvent j∈K ∧ m≤actualGraphNativeFullJetPressure (g ε) j) ∧
    (∀i:Ix3,ActualGraphLocalScalarHolderBound (ball p r) α D (graphDir (endUnitAxis i) (u ε))) ∧
    (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball p r→
      (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (g ε) i.succ (actualGraphFullJetDisplay (u ε) y))
        (actualGraphVerticalOriginalLowerSource (g ε)∘actualGraphFullJetDisplay (u ε)) φ x)=0))
 (small:∀t>0,∃η∈Ioc (0:ℝ) θ,∀ε∈Ioo (0:ℝ) η,∀x∈ball p r,∀j:Ix3,|fderiv ℝ (u ε) x (endUnitAxis j)|≤t)
 (ambient:∀n:ℕ,∀i j:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) θ,∀z∈K,‖iteratedFDeriv ℝ n (fun w=>g ε w i j) z‖≤C)
 (height:∀γ∈Ioo (0:ℝ) 1,∃B≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈ball p r,|u ε x|≤B*ε^γ):
 ∃R∈Ioo (0:ℝ) r,∀σ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p R,
    ‖iteratedFDeriv ℝ n (u ε) x‖≤C*ε^σ:=by
 classical
 let I:=Ioo (0:ℝ) θ
 have native(e:I):=fields e e.property
 let o:=fun e:I=>c30rTod5OriginalPositivePhysicalFullJetRoom (g e) W
 obtain ⟨c,cp,KJ,_,cv,mem,openJ,allJ,ell⟩:=
   c30rTod6_the_actual_metric_family_with_one_material_clock_reserve_supplies_its_own_convex_small_slope_full_jet_box_and_its_true_uniform_elliptic_symbol
     (fun e:I=>g e) W K W.isOpen Kc Kv KW A A₁ ν ℓ Ap A₁p np lp (fun e=>(native e).2.1) (fun e=>(native e).2.2.1)
     (fun e z hz=>by
        obtain ⟨det,sym,clock,inv,_,frame⟩:=(native e).1 z (KW hz)
        exact ⟨det,inv,clock,sym,frame⟩)
 have prices:=allJ (fun n i j=>by obtain ⟨B,Bp,pr⟩:=ambient n i j;exact ⟨B,Bp,fun e=>pr e e.property⟩)
 obtain ⟨ell0,ellp,symbol⟩:=ell m mp
 obtain ⟨s,sp,slope⟩:=small (c/3) (by positivity)
 obtain ⟨H,Hp,head,headp,ht⟩:=height (1/2) (by constructor <;> norm_num)
 let δ:=min 1 (min s head)
 have δp:0<δ:=lt_min zero_lt_one (lt_min sp.1 headp)
 let Id:=Ioo (0:ℝ) δ
 letI:Nonempty ↥Id:=⟨⟨δ/2,half_pos δp,half_lt_self δp⟩⟩
 have upper(e:Id):e.val∈Ioo (0:ℝ) s:=⟨e.property.1,e.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
 let up(e:Id):I:=⟨e.val,(upper e).1,(upper e).2.trans_le sp.2⟩
 let F:=fun (e:Id)(i:Ix3)=>actualGraphVerticalFrozenJetFlux (g e) i.succ
 let G:=fun (e:Id)=>actualGraphVerticalOriginalLowerSource (g e)
 let j:=fun (e:Id)=>actualGraphFullJetDisplay (u e.val)
 let O:=fun (e:Id)=>o (up e)
 let mat:=fun (e:Id)=>actualGraphJetLeadingMatrix (F e) (j e)
 have inside(e:Id)(x:V)(hx:x∈ball p r):j e x∈KJ:=by
   apply (mem _).2
   refine ⟨((native (up e)).2.2.2.2.1 x hx).1,?_⟩
   exact ((trueSlopeNormMV _ _ (c/3) (by positivity) (slope e (upper e) x hx)).1).trans (by linarith)
 have sm(e:Id):ContDiffOn ℝ ∞ (u e.val) (ball p r):=(native (up e)).2.2.2.1
 have dbd(e:Id)(x:V)(hx:x∈ball p r):‖fderiv ℝ (u e.val) x‖≤c:=
   ((trueSlopeNormMV _ _ (c/3) (by positivity) (slope e (upper e) x hx)).2).trans (by linarith)
 have sign(e:Id)(x:V)(hx:x∈ball p r): (∀i k,mat e x i k=mat e x k i) ∧
   ∀v:V,ell0*‖v‖^2≤spinPhysicalQuadratic (mat e x) (fun i=>v i):=
   symbol (up e) _ (inside e x hx) (((native (up e)).2.2.2.2.1 x hx).2)
 have hbound(e:Id)(x:V)(hx:x∈ball p r):|u e.val x|≤H:=by
   have h:=ht e ⟨e.property.1,e.property.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ x hx
   exact h.trans (mul_le_of_le_one_right Hp (Real.rpow_le_one e.property.1.le (e.property.2.le.trans (min_le_left _ _)) (by norm_num)))
 let R:=min (r/3) (1/2)
 have Rp:0<R:=lt_min (by positivity) (by norm_num)
 have R1:R≤1/2:=min_le_right _ _
 have Rr:R≤r/3:=min_le_left _ _
 have sub:ball p (2*R)⊆ball p r:=ball_subset_ball (by linarith only [rp,Rr])
 have sub₀:ball p R⊆ball p r:=(ball_subset_ball (by linarith only [Rp]:R≤2*R)).trans sub
 let P:=H+c+D
 have Pp:0≤P:=by dsimp only [P];positivity
 have cP:c≤P:=by dsimp only [P];linarith only [Hp,Dp]
 have DP:D≤P:=by dsimp only [P];linarith only [Hp,cp]
 have uH(e:Id):ActualGraphLocalScalarHolderBound (ball p R) α P (u e.val):=by
   refine ⟨fun x hx=>(hbound e x (sub₀ hx)).trans (by dsimp only [P];linarith only [cp,Dp]),?_⟩
   intro x hx y hy
   have lip:=Convex.norm_image_sub_le_of_norm_fderiv_le
     (fun x (hx:x∈ball p r)=>((sm e).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
     (dbd e) (convex_ball p r) (sub₀ hy) (sub₀ hx)
   have diam:‖x-y‖≤1:=by
     rw [←dist_eq_norm];have h:=dist_triangle x p y;rw [dist_comm p y] at h
     linarith only [h,mem_ball.mp hx,mem_ball.mp hy,R1]
   rw [Real.norm_eq_abs] at lip
   exact lip.trans (mul_le_mul cP (actualGraph_norm_le_fractional_power_on_small_scale _ _ (norm_nonneg _) diam ap a1.le) (norm_nonneg _) Pp)
 have vH(e:Id)(i:Ix3):ActualGraphLocalScalarHolderBound (ball p R) α P (graphDir (endUnitAxis i) (u e.val)):=
   actualGraph_Holder_local_mono_constant _ _ _ _ DP _ (actualGraph_local_Holder_mono_domain _ _ sub₀ _ _ _ ((native (up e)).2.2.2.2.2.1 i))
 have wk(e:Id)(W':Opens V)(sub':(W':Set V)⊆ball p r)(φ:V→ℝ)(hφ:SmoothLocalTest W' φ):
     (∫x,stationaryGraphWeakIntegrand (fun y i=>F e i (j e y)) (G e∘j e) φ x)=0:=
   (native (up e)).2.2.2.2.2.2 φ hφ.1 hφ.2.1 (hφ.2.2.trans sub')
 have fp(k:ℕ):∃B≥0,∀e:Id,∀q∈KJ,(∀i:Ix3,‖iteratedFDeriv ℝ k (F e i) q‖≤B) ∧ ‖iteratedFDeriv ℝ k (G e) q‖≤B:=by
   obtain ⟨B,Bp,pr⟩:=prices k
   exact ⟨B,Bp,fun e q hq=>⟨fun i=>(pr (up e) q hq).1 i.succ,(pr (up e) q hq).2⟩⟩
 have fo(e:Id):IsOpen (O e):=(openJ (up e)).1
 have ko(e:Id):KJ⊆O e:=(openJ (up e)).2.1
 have fs(e:Id)(i:Ix3):ContDiffOn ℝ ∞ (F e i) (O e):=(openJ (up e)).2.2.1 i.succ
 have gs(e:Id):ContDiffOn ℝ ∞ (G e) (O e):=(openJ (up e)).2.2.2
 obtain ⟨r₁,r₁p,rr,S,S0,matH,hess⟩:=c30rTod6_the_nonstationary_graphs_on_the_same_true_regular_jet_chamber_pay_a_common_initial_holder_hessian_from_only_their_original_holder_slopes
       p R α ell0 P Rp R1 ap a1 ellp Pp (fun e:Id=>u e.val) O (fun _=>KJ) fo (fun _=>cv) ko F G fs gs
       (fun e=>(sm e).mono sub) (fun e x hx=>ko e (inside e x (sub hx))) (fun e x hx=>inside e x (sub₀ hx))
       (fun e=>wk e ⟨ball p (2*R),isOpen_ball⟩ sub) (fun k _=>fp k) uH vH
       (fun e x hx=>(sign e x (sub₀ hx)).1) (fun e x hx=>(sign e x (sub₀ hx)).2)
 let U:Opens V:=⟨ball p r₁,isOpen_ball⟩
 have sr:(U:Set V)⊆ball p R:=ball_subset_ball (by linarith only [rr,Rp])
 have sr₀:(U:Set V)⊆ball p r:=sr.trans sub₀
 have b0(Iw:List Ix3)(n:Iw.length≤2):∃C≥0,∀e:Id,ActualGraphLocalScalarHolderBound U α C (actualGraphIteratedAxisDerivative Iw (u e.val)):=by
   cases Iw with
   | nil=>exact ⟨P,Pp,fun e=>actualGraph_local_Holder_mono_domain _ _ sr _ _ _ (uH e)⟩
   | cons i rest=>
     cases rest with
     | nil=>exact ⟨P,Pp,fun e=>actualGraph_local_Holder_mono_domain _ _ sr _ _ _ (vH e i)⟩
     | cons k tail=>
       cases tail with
       | nil=>exact ⟨S,S0,fun e=>hess e i k⟩
       | cons i' t=>simp at n
 let JB:=1+c+‖actualGraphWrittenDualCLM‖*(9*S)
 have J0:0≤JB:=by dsimp only [JB];positivity
 have Jbound(e:Id)(x:V)(hx:x∈U):‖fderiv ℝ (j e) x‖≤JB:=
   c30rTod5_the_literal_full_graph_jet_has_a_uniform_differential_from_its_own_first_and_second_slots _ _ c S cp.le S0
      (((sm e).contDiffAt (isOpen_ball.mem_nhds (sr₀ hx))).of_le (by simp)) (dbd e x (sr₀ hx)) (fun i k=>(hess e i k).1 x hx)
 have all:=c30rTod6_the_actual_buffered_smooth_nonlinear_graph_family_has_uniform_spatial_frechet_jets_of_every_prescribed_order_on_each_preassigned_interior_compact
       U α ell0 S ap a1 ellp S0 (fun e:Id=>u e.val) O fo F G fs gs
       (fun e=>(sm e).mono sr₀) (fun e x hx=>ko e (inside e x (sr₀ hx))) (fun e=>wk e U sr₀)
       ⟨JB,J0,Jbound⟩ (fun k=>by obtain ⟨B,Bp,est⟩:=fp k;exact ⟨B,Bp,fun e x hx=>est e _ (inside e x (sr₀ hx))⟩)
       b0 (fun e x hx=>(sign e x (sr₀ hx)).1) (fun e x hx=>(sign e x (sr₀ hx)).2)
       (fun e i k=>actualGraph_local_Holder_mono_domain _ _ sr _ _ _ (matH e i k))
 let pick(t:ℝ):Id:=if h:t∈Id then ⟨t,h⟩ else ⟨δ/2,half_pos δp,half_lt_self δp⟩
 have late(a:ℝ)(ha:0<a):∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 a:=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha))
 have pickEq:∀ᶠ t:ℝ in 𝓝[>] 0,(pick t).val=t:=(late δ δp).mono fun t ht=>by
   have ok:t∈Id:=ht
   simp only [pick,dif_pos ok]
 refine ⟨r₁/2,⟨half_pos r₁p,by linarith only [rr,Rr,r₁p]⟩,?_⟩
 intro σ sσ n
 let γ:=(1+σ)/2
 have γs:σ<γ:=by dsimp [γ];linarith only [sσ.2]
 have γb:γ∈Ioo (0:ℝ) 1:=by dsimp [γ];constructor <;> linarith only [sσ.1,sσ.2]
 obtain ⟨B,Bp,δ₁,dp,hB⟩:=height γ γb
 obtain ⟨C,Cp,est⟩:=c30rTod6_local_uniform_spatial_jets_and_a_true_subcritical_height_give_every_frechet_derivative_of_the_same_physical_roof_its_interior_rate
   (𝓝[>] (0:ℝ)) id (fun t:ℝ=>u (pick t).val) p (r₁/2) r₁ γ σ (half_pos r₁p) (half_lt_self r₁p) γs
   (fun t=>(sm (pick t)).mono sr₀) ((late 1 zero_lt_one).mono fun _ h=>⟨h.1,h.2.le⟩)
   ⟨B,Bp,by filter_upwards [pickEq,late δ₁ dp] with t eq h x hx;rw [eq];exact hB t h x (sr₀ hx)⟩
   (fun Jt jc js k=>by obtain ⟨B,Bp,pay⟩:=all Jt jc js k;exact ⟨B,Bp,fun t=>pay (pick t)⟩) n
 have due:∀ᶠ ε:ℝ in 𝓝[>] 0,∀x∈closedBall p (r₁/2),‖iteratedFDeriv ℝ n (u ε) x‖≤C*ε^σ:=by
   filter_upwards [pickEq,est] with t eq paid
   simpa only [eq,id_eq] using paid
 obtain ⟨a,pa,onBall⟩:=Metric.mem_nhdsWithin_iff.mp due
 refine ⟨C,Cp,a,pa,?_⟩
 intro ε he
 exact onBall ⟨(mem_ball.mpr (by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2)),he.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_extreme_nonlinear_roof_with_its_own_time_source_and_ambient_metric_jets_pays_each_derivative_at_every_strictly_subcritical_rate
