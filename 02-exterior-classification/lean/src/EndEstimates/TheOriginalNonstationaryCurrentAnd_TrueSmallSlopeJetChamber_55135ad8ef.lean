import C30RTod6TheActualNonstationaryWeakGraphEquationPaysAUniformInteriorHolderGainForEachTrueSpatialWordOfTheSameRoof
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_HOLDER_SOURCE_R2
namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet

private theorem trueJetOuterPriceMS {T:Type*}(U:Set V)(K:T→Set J)(cv:∀t,Convex ℝ (K t))(j:T→V→J)
 (O:T→Set J)(op:∀t,IsOpen (O t))(ko:∀t,K t⊆O t)(inK:∀t,MapsTo (j t) U (K t))
 (α L b d:ℝ)(lp:0≤L)(bp:0≤b)(dp:0≤d)(P:T→J→ℝ)(sm:∀t,ContDiffOn ℝ ∞ (P t) (O t))
 (jp:∀t x,x∈U→∀y∈U,‖j t x-j t y‖≤L*‖x-y‖^α)
 (rows:∀t q,q∈K t→|P t q|≤b ∧ ‖fderiv ℝ (P t) q‖≤d):
 ∀t,ActualGraphLocalScalarHolderBound U α (b+d*L) (P t∘j t):=by
 intro t
 constructor
 · intro x hx;exact ((rows t _ (inK t hx)).1).trans (le_add_of_nonneg_right (mul_nonneg dp lp))
 · intro x hx y hy
   have h:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun z (hz:z∈K t)=>((sm t).contDiffAt ((op t).mem_nhds (ko t hz))).differentiableAt (by simp)) (fun z hz=>(rows t z hz).2) (cv t) (inK t hy) (inK t hx)
   rw [Real.norm_eq_abs] at h
   exact h.trans ((mul_le_mul_of_nonneg_left (jp t x hx y hy) dp).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bp) (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Start the nonstationary Schauder induction before there is any Hessian
bound.  Common prices of orders zero to two are taken on a genuine convex
jet box, not along an unknown second derivative.  The source still
contains the literal time derivative of the three physical flux slots. -/
theorem c30rTod6_the_nonstationary_graphs_on_the_same_true_regular_jet_chamber_pay_a_common_initial_holder_hessian_from_only_their_original_holder_slopes
 {T:Type*}(z:V)(R α ℓ P:ℝ)(rp:0<R)(r1:R≤1/2)(ap:0<α)(a1:α<1)(lp:0<ℓ)(pp:0≤P)
 (u:T→V→ℝ)(O K:T→Set J)(op:∀t,IsOpen (O t))(cv:∀t,Convex ℝ (K t))(ko:∀t,K t⊆O t)
 (F:T→Ix3→J→ℝ)(G:T→J→ℝ)(fs:∀t i,ContDiffOn ℝ ∞ (F t i) (O t))(gs:∀t,ContDiffOn ℝ ∞ (G t) (O t)):
 let Ω:Opens V:=⟨ball z (2*R),isOpen_ball⟩
 let j:=fun t=>actualGraphFullJetDisplay (u t)
 let A:=fun t=>actualGraphJetLeadingMatrix (F t) (j t)
 (∀t,ContDiffOn ℝ ∞ (u t) Ω)→(∀t,MapsTo (j t) Ω (O t))→(∀t,MapsTo (j t) (ball z R) (K t))→
 (∀t φ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand (fun y i=>F t i (j t y)) (G t∘j t) φ x)=0)→
 (∀n:ℕ,n≤2→∃c≥0,∀t q,q∈K t→(∀i,‖iteratedFDeriv ℝ n (F t i) q‖≤c) ∧ ‖iteratedFDeriv ℝ n (G t) q‖≤c)→
 (∀t,ActualGraphLocalScalarHolderBound (ball z R) α P (u t))→
 (∀t i,ActualGraphLocalScalarHolderBound (ball z R) α P (graphDir (endUnitAxis i) (u t)))→
 (∀t x,x∈ball z R→∀i j,A t x i j=A t x j i)→
 (∀t x,x∈ball z R→∀v:V,ℓ*‖v‖^2≤spinPhysicalQuadratic (A t x) (fun i=>v i))→
 ∃r>0,r≤R/8 ∧ ∃S≥0,(∀t i j,ActualGraphLocalScalarHolderBound (ball z R) α S (fun x=>A t x i j)) ∧
       ∀t i j,ActualGraphLocalScalarHolderBound (ball z r) α S (fun x=>graphCoreHessian (u t) x i j):=by
 intro Ω j A uc maps inK weak jetPrice uH vH sy el
 let U:=ball z R
 let slope:=fun t i=>graphDir (endUnitAxis i) (u t)
 have diam:∀x∈U,∀y∈U,‖x-y‖≤1:=by
   intro x hx y hy;rw [←dist_eq_norm]
   have h:=dist_triangle x z y
   have px:=mem_ball.mp hx;have py:=mem_ball.mp hy;rw [dist_comm z y] at h
   linarith only [px,py,h,r1]
 let L:=1+P+3*P
 have Lp:0≤L:=by dsimp [L];positivity
 have jH(t:T):∀x∈U,∀y∈U,‖j t x-j t y‖≤L*‖x-y‖^α:=
   actualGraph_Holder_true_full_jet_from_same_scalar_slots U (u t) (slope t) α P P ap a1.le pp pp diam (uH t) (vH t) (fun _ _ _=>rfl)
 obtain ⟨B₀,B₀p,p₀⟩:=jetPrice 0 (by decide)
 obtain ⟨B₁,B₁p,p₁⟩:=jetPrice 1 (by decide)
 obtain ⟨B₂,B₂p,p₂⟩:=jetPrice 2 (by decide)
 let cG:=B₀+B₁*L
 have gp:0≤cG:=by dsimp [cG];positivity
 have gH:=trueJetOuterPriceMS U K cv j O op ko inK α L B₀ B₁ Lp B₀p B₁p G gs jH (fun t q h=>⟨by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (p₀ t q h).2,by simpa only [norm_iteratedFDeriv_one] using (p₁ t q h).2⟩)
 let cD:=B₁+B₂*L
 have dp:0≤cD:=by dsimp [cD];positivity
 have price(i:Ix3)(v:J)(vp:‖v‖≤1):∀t,ActualGraphLocalScalarHolderBound U α cD ((fun q=>fderiv ℝ (F t i) q v)∘j t):=by
   apply trueJetOuterPriceMS U K cv j O op ko inK α L B₁ B₂ Lp B₁p B₂p _ (fun t=>((fs t i).fderiv_of_isOpen (op t) (m:=∞) (by simp)).clm_apply contDiffOn_const) jH
   intro t q h
   have d₁:‖fderiv ℝ (F t i) q‖≤B₁:=by simpa only [norm_iteratedFDeriv_one] using (p₁ t q h).1 i
   have df:=((fs t i).fderiv_of_isOpen (op t) (m:=∞) (by simp)).contDiffAt ((op t).mem_nhds (ko t h))
   have d₂:=norm_iteratedFDeriv_clm_apply_const (c:=v) df (by simp : (1:ℕ∞ω)≤∞)
   rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at d₂
   constructor
   · rw [←Real.norm_eq_abs]
     exact ((fderiv ℝ (F t i) q).le_opNorm v).trans ((mul_le_mul d₁ vp (norm_nonneg _) B₁p).trans_eq (mul_one _))
   · exact d₂.trans ((mul_le_mul vp ((p₂ t q h).1 i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
 have ax(i:Ix3):‖endUnitAxis i‖=1:=horizon_appendix_endUnitAxis_norm i
 have aH(t:T)(i k:Ix3):ActualGraphLocalScalarHolderBound U α cD (fun x=>A t x i k):=
   price i (0,0,endUnitAxis k) (by simp [Prod.norm_def,ax]) t
 let b:=cD+2*P*cD
 have bp:0≤b:=by dsimp [b];positivity
 let nF:=fun t=>actualGraphJetNondivergenceSource (F t) (G t) (j t) (slope t)
 have src(t:T):ActualGraphLocalScalarHolderBound U α (cG+3*b) (nF t):=by
   let f:=fun i x=>fderiv ℝ (F t i) (j t x) (endUnitAxis i,0,0)+slope t i x*fderiv ℝ (F t i) (j t x) (0,1,0)
   have rows(i:Ix3):ActualGraphLocalScalarHolderBound U α b (f i):=
     actualGraph_Holder_local_add U α _ _ _ _ (price i (endUnitAxis i,0,0) (by simp [Prod.norm_def,ax]) t)
      (actualGraph_local_scalar_Holder_product U α P cD pp dp _ _ (vH t i) (price i (0,1,0) (by simp [Prod.norm_def]) t))
   have ss:=actualGraph_Holder_local_scalar_sum U α (Finset.univ:Finset Ix3) (fun _=>b) f (fun i _=>rows i)
   have sn:=actualGraph_Holder_local_scalar_scaled U α _ (-1) _ ss
   have sn':ActualGraphLocalScalarHolderBound U α (3*b) (fun x=> -(∑i:Ix3,f i x)):=by simpa [abs_neg,Finset.sum_const,nsmul_eq_mul] using sn
   have add:=actualGraph_Holder_local_add U α cG (3*b) _ _ (gH t) sn'
   exact actualGraph_Holder_local_congr U α _ _ _ add (fun x _=>by simp only [nF,actualGraphJetNondivergenceSource,f,Function.comp_apply,sub_eq_add_neg])
 let B:=P+(cG+3*b)+1
 have pB:0<B:=by dsimp [B];positivity
 have lp₁:P≤B:=by dsimp [B];linarith only [gp,bp]
 have lp₂:cG+3*b≤B:=by dsimp [B];linarith only [pp]
 have zz(t:T)(i:Ix3):ActualGraphLocalScalarHolderBound U α 0 (fun _=>0):=by constructor <;> intros <;> simp
 obtain ⟨r,h,rr,C,Cp,gain⟩:=c30rTod6_the_same_true_linear_holder_hessian_has_a_common_ball_and_price_for_all_coefficient_fields_with_the_original_elliptic_and_holder_reserves z R α ℓ cD 0 rp (by linarith only [r1]) ap a1 lp dp le_rfl A (fun _ _ _=>0) aH zz sy el
 refine ⟨r,h,rr,cD+C*B,by positivity,fun t i k=>actualGraph_Holder_local_mono_constant _ _ _ _ (le_add_of_nonneg_right (mul_nonneg Cp pB.le)) _ (aH t i k),?_⟩
 intro t i k
 have sub:U⊆(Ω:Set V):=ball_subset_ball (by linarith only [rp])
 have eq(x:V)(hx:x∈U):actualNewtonMatrixContraction (A t) (graphCoreHessian (u t)) x=actualGraphDriftCorrectedLoad (nF t) (fun _ _=>0) (u t) x:=by
   have p:=actualGraph_true_C2_tilted_weak_limit_pays_the_same_classical_nonstationary_full_jet_equation Ω (O t) (op t) (u t) ((uc t).of_le (by simp)) (F t) (G t) (fun n=>(fs t n).of_le (by simp)) (gs t).continuousOn (maps t) (weak t) x (sub hx)
   change (∑i:Ix3,∑k:Ix3,A t x i k*graphCoreHessian (u t) x i k)=_
   simp only [actualGraphTiltedWrittenJetResidual,Finset.sum_add_distrib] at p
   simp only [actualGraphDriftCorrectedLoad,zero_mul,Finset.sum_const_zero,sub_zero,nF,actualGraphJetNondivergenceSource]
   have rd(i:Ix3):slope t i x=(j t x).2.2 i:=(actualGraph_same_regraph_actual_slope_in_Appendix_axis (u t) x i).symm
   simp only [rd]
   change (∑i:Ix3,∑k:Ix3,fderiv ℝ (F t i) (j t x) (0,0,endUnitAxis k)*graphCoreHessian (u t) x i k)=G t (j t x)-∑i:Ix3,(fderiv ℝ (F t i) (j t x) (endUnitAxis i,0,0)+(j t x).2.2 i*fderiv ℝ (F t i) (j t x) (0,1,0))
   rw [Finset.sum_add_distrib]
   exact by linarith only [p]
 have s:=(gain t (u t) (nF t) B pB ((uc t).of_le (by simp)) (fun x hx=>((uH t).1 x hx).trans lp₁) (actualGraph_Holder_local_mono_constant _ _ _ _ lp₂ _ (src t)) (fun _ hx=>eq _ hx)).2 i k
 exact actualGraph_Holder_local_mono_constant _ _ _ _ (le_add_of_nonneg_left dp) _ s
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_nonstationary_graphs_on_the_same_true_regular_jet_chamber_pay_a_common_initial_holder_hessian_from_only_their_original_holder_slopes
