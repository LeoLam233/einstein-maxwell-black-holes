import TOD4_GRAPH_ACTUAL_INDEXED_TRUE_PRESSURE_COMMON_NATIVE_FIRST_JET
import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_LOCAL_REGULAR
import TOD4_TOD5_GRAPH_ACTUAL_THE_ONE_COMPACT_PHYSICAL_TILTED_JET_FAMILY_PRODUCES_ITS_OWN_UNIFORM_ELLIPTIC_SYMBOL_ON_A_FULL_BUFFER_R5

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet

private theorem tod6_same_compact_field_has_one_norm_price
 {A B:Type*}[TopologicalSpace A][SeminormedAddCommGroup B]
 (K:Set A)(kc:IsCompact K)(f:A→B)(fc:ContinuousOn f K):∃d≥0,∀p∈K,‖f p‖≤d:=by
 classical
 by_cases ne:K.Nonempty
 · obtain ⟨z,zk,zmax⟩:=kc.exists_isMaxOn ne fc.norm
   exact ⟨‖f z‖,norm_nonneg _,fun x hx=>zmax hx⟩
 · exact ⟨0,le_rfl,fun x hx=>(ne ⟨x,hx⟩).elim⟩

private theorem tod6_true_compact_test_coordinates_pay_the_shifted_chords
 (K:Set J)(kv:Convex ℝ K)(u:V→ℝ)(z:V)(R d:ℝ)(hd:3*R<d)
 (inK:MapsTo (actualGraphFullJetDisplay u) (closedBall z d) K):
 ∀i:Ix3,∀h:ℝ,0 < |h| → |h| < R → ∀ᵐ x ∂(volume:Measure V),x∈closedBall z (2*R)→
 ∀t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis i) h x t∈K:=by
 intro i h _p small
 apply Eventually.of_forall
 intro x hx t ht
 have e:‖endUnitAxis i‖=1:=by
   rw [endUnitAxis_basis]
   exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
 have h0:0≤R:=(abs_nonneg h).trans small.le
 have x2:‖x-z‖≤2*R:=by simpa only [mem_closedBall,dist_eq_norm] using hx
 have y:x+h • endUnitAxis i∈closedBall z d:=by
   rw [mem_closedBall,dist_eq_norm,show x+h • endUnitAxis i-z=(x-z)+h • endUnitAxis i by abel]
   refine (norm_add_le _ _).trans ?_
   rw [norm_smul,Real.norm_eq_abs,e,mul_one]
   linarith only [hd,small,x2]
 have xx:x∈closedBall z d:=closedBall_subset_closedBall (by linarith only [hd,h0]) hx
 unfold actualGraphOriginalChord
 exact kv (inK xx) (inK y) (sub_nonneg.mpr ht.2) ht.1 (by ring)

set_option maxHeartbeats 1000000 in
set_option diagnostics true in
private theorem tod6_compact_joint_full_jet_regular_fields_with_a_source_produce_their_uniform_local_holder_price
 {I:Type*}(F₀:ℝ→Ix3→J→ℝ)(H₀:ℝ→J→ℝ)(O:Opens QJ)
 (fs:∀i,ContDiffOn ℝ ∞ (fun q:QJ=>F₀ q.1 i q.2) O)
 (gs:ContDiffOn ℝ ∞ (fun q:QJ=>H₀ q.1 q.2) O)
 (dfs:∀i,ContinuousOn (fun q:QJ=>fderiv ℝ (F₀ q.1 i) q.2) O)
 (dgs:ContinuousOn (fun q:QJ=>fderiv ℝ (H₀ q.1) q.2) O)
 (K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:Icc (0:ℝ) 1 ×ˢ K⊆O)
 (ell:ℝ)(ep:0<ell)
 (elliptic:∀t∈Icc (0:ℝ) 1,∀q∈K,∀v:V,ell*‖v‖^2≤∑i:Ix3,(∑j:Ix3,fderiv ℝ (F₀ t i) q (0,0,endUnitAxis j)*v j)*v i)
 (s:I→ℝ)(sp:∀a,s a∈Icc (0:ℝ) 1)(u:I→V→ℝ)(L:NNReal)(lip:∀a,LipschitzWith L (u a))
 (z:V)(R d:ℝ)(rp:0<R)(r1:R≤1)(hd:3*R<d)
 (B:Opens V)(big:closedBall z d⊆B)(uc:∀a,ContDiffOn ℝ 1 (u a) B)
 (inK:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (closedBall z d) K)
 (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
   (∫x,stationaryGraphWeakIntegrand (fun x i=>F₀ (s a) i (actualGraphFullJetDisplay (u a) x))
     (fun x=>H₀ (s a) (actualGraphFullJetDisplay (u a) x)) φ x)=0):
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀a,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u a) ∧
 ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u a)):=by
 classical
 let P:=Icc (0:ℝ) 1
 have pc:IsCompact P:=isCompact_Icc
 let Kp:Set QJ:=P×ˢK
 have kpc:IsCompact Kp:=pc.prod kc
 let F:=fun (a:I)(i:Ix3)=>F₀ (s a) i
 let H:=fun (a:I)=>H₀ (s a)
 have prices(i:Ix3):∃m≥0,∀q∈Kp,‖fderiv ℝ (F₀ q.1 i) q.2‖≤m:=
   tod6_same_compact_field_has_one_norm_price Kp kpc (fun q:QJ=>fderiv ℝ (F₀ q.1 i) q.2) ((dfs i).mono KO)
 choose m mn mf using prices
 obtain ⟨b,bn,bf⟩:=tod6_same_compact_field_has_one_norm_price Kp kpc (fun q:QJ=>fderiv ℝ (H₀ q.1) q.2) (dgs.mono KO)
 let D:=b+∑i:Ix3,m i
 have Dn:0≤D:=add_nonneg bn (Finset.sum_nonneg (fun i _=>mn i))
 have boundF(a:I)(i:Ix3)(p:J)(pk:p∈K):‖fderiv ℝ (F a i) p‖≤D:=by
   exact (mf i (s a,p) ⟨sp a,pk⟩).trans ((Finset.single_le_sum (fun j _=>mn j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left bn))
 have boundG(a:I)(p:J)(pk:p∈K):‖fderiv ℝ (H a) p‖≤D:=
   (bf (s a,p) ⟨sp a,pk⟩).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>mn i)))
 have mem(a:I){p:J}(pk:p∈K):(s a,p)∈O:=KO ⟨sp a,pk⟩
 have tag(a:I):Continuous (fun p:J=>(s a,p)):=continuous_const.prodMk continuous_id
 have inside(a:I):MapsTo (fun p:J=>(s a,p)) K O:=fun _ h=>mem a h
 have insert(a:I)(p:J):ContDiffAt ℝ ∞ (fun x:J=>(s a,x)) p:=contDiffAt_const.prodMk contDiffAt_id
 have DF(a:I)(i:Ix3)(p:J)(pk:p∈K):DifferentiableAt ℝ (F a i) p:=
   (((fs i).contDiffAt (O.isOpen.mem_nhds (mem a pk))).comp p (insert a p)).differentiableAt (by simp)
 have DG(a:I)(p:J)(pk:p∈K):DifferentiableAt ℝ (H a) p:=
   ((gs.contDiffAt (O.isOpen.mem_nhds (mem a pk))).comp p (insert a p)).differentiableAt (by simp)
 have dFc(a:I)(i:Ix3):ContinuousOn (fderiv ℝ (F a i)) K:=(dfs i).comp (tag a).continuousOn (inside a)
 have dGc(a:I):ContinuousOn (fderiv ℝ (H a)) K:=dgs.comp (tag a).continuousOn (inside a)
 have trueJet(a:I):ContinuousOn (actualGraphFullJetDisplay (u a)) (closedBall z d):=
    ((actualGraph_full_jet_local_regular B B.isOpen (u a) 0 (by simpa using uc a)).continuousOn).mono big
 have fInt(a:I)(i:Ix3):IntegrableOn (fun x=>F a i (actualGraphFullJetDisplay (u a) x)) (closedBall z d) volume:=
   ((((fs i).continuousOn.comp (tag a).continuousOn (inside a)).comp (trueJet a) (inK a))).integrableOn_compact (isCompact_closedBall _ _)
 have gInt(a:I):IntegrableOn (fun x=>H a (actualGraphFullJetDisplay (u a) x)) (closedBall z d) volume:=
   (((gs.continuousOn.comp (tag a).continuousOn (inside a)).comp (trueJet a) (inK a))).integrableOn_compact (isCompact_closedBall _ _)
 obtain ⟨α,C,ap,al,cp,slopes⟩:=actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet
    F H u L lip z R d ell D rp r1 hd ep Dn (fun _=>K) DF dFc DG dGc boundF boundG
    (fun a=>elliptic (s a) (sp a)) (fun a=>tod6_true_compact_test_coordinates_pay_the_shifted_chords K kv (u a) z R d hd (inK a)) fInt gInt weak
 obtain ⟨h,hn,ht⟩:=tod6_same_compact_field_has_one_norm_price K kc (fun q:J=>q.2.1) (continuous_fst.comp continuous_snd).continuousOn
 let T:=max C (max h (L:ℝ))
 have cT:C≤T:=le_max_left _ _
 have hT:h≤T:=(le_max_left h (L:ℝ)).trans (le_max_right _ _)
 have LT:(L:ℝ)≤T:=(le_max_right h (L:ℝ)).trans (le_max_right _ _)
 have inner:ball z (R/2)⊆closedBall z d:=(ball_subset_ball (by linarith only [hd,rp])).trans ball_subset_closedBall
 refine ⟨α,T,ap,al,cp.trans cT,?_⟩
 intro a
 constructor
 · constructor
   · intro x hx
     have hh:=ht (actualGraphFullJetDisplay (u a) x) (inK a (inner hx))
     change ‖u a x‖≤h at hh
     exact (show |u a x|≤h from hh).trans hT
   · intro x hx y hy
     have dx:dist x y≤1:=by
       exact (dist_triangle x z y).trans (by rw [dist_comm z y];have X:=mem_ball.mp hx;have Y:=mem_ball.mp hy; linarith only [X,Y,r1])
     have dp:dist x y≤(dist x y)^α:=by
       by_cases e:dist x y=0
       · rw [e,Real.zero_rpow ap.ne']
       · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dist_nonneg (Ne.symm e)) dx al.le
     have lh:= (lip a).dist_le_mul x y
     rw [Real.dist_eq,dist_eq_norm] at lh
     rw [dist_eq_norm] at dp
     exact lh.trans ((mul_le_mul_of_nonneg_left dp L.coe_nonneg).trans (mul_le_mul_of_nonneg_right LT (Real.rpow_nonneg (norm_nonneg _) _)))
 · intro i
   have dims:=slopes a i
   exact ⟨fun x hx=>(dims.1 x hx).trans cT,fun x hx y hy=>(dims.2 x hx y hy).trans (mul_le_mul_of_nonneg_right cT (Real.rpow_nonneg (norm_nonneg _) _))⟩

set_option maxHeartbeats 800000 in
set_option diagnostics true in
/-- In the *regular physical writing* the metric is generally not stationary.
Keep the original lower height source even at a fixed comparison radius.
On one compact convex positive chamber of the true metric family, compactness
bounds both coefficient derivatives and Lorentz positivity gives ellipticity.
The genuine weak graph equation then supplies one common Hölder exponent
and price for all three actual slopes and the actual height. -/
theorem c30rTod6_the_genuine_nonautonomous_tilted_graph_equation_supplies_its_own_common_four_Holder_slots_on_the_same_buffered_physical_rim
 {I:Type*}(G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)
 (pressure:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2)
 (K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:Icc (0:ℝ) 1 ×ˢ K⊆O)
 (s:I→ℝ)(sp:∀a,s a∈Icc (0:ℝ) 1)(u:I→V→ℝ)(L:NNReal)(lip:∀a,LipschitzWith L (u a))
 (z:V)(R d:ℝ)(rp:0<R)(r1:R≤1)(hd:3*R<d)
 (B:Opens V)(big:closedBall z d⊆B)(uc:∀a,ContDiffOn ℝ 1 (u a) B)
 (inK:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (closedBall z d) K)
 (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
  (∫x,stationaryGraphWeakIntegrand
    (fun x i=>actualGraphVerticalFrozenJetFlux (G (s a)) i.succ (actualGraphFullJetDisplay (u a) x))
    (fun x=>actualGraphVerticalOriginalLowerSource (G (s a)) (actualGraphFullJetDisplay (u a) x)) φ x)=0):
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀a,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u a) ∧
 ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u a)):=by
  have raw:=actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source G U O gS gN EV pressure
  have chamber:=actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
    G U O gS gN gSym gLor EV pressure (Icc (0:ℝ) 1) isCompact_Icc K kc KO 0 (by exact ⟨le_rfl,zero_le_one⟩)
  obtain ⟨_,ell,ep,_,_,elliptic,_⟩:=chamber
  exact tod6_compact_joint_full_jet_regular_fields_with_a_source_produce_their_uniform_local_holder_price
    (fun t i=>actualGraphVerticalFrozenJetFlux (G t) i.succ) (fun t=>actualGraphVerticalOriginalLowerSource (G t)) O
    (fun i=>raw.1 i.succ) raw.2.1 (fun i=>(raw.2.2.1 i.succ).continuousOn) raw.2.2.2.continuousOn
    K kc kv KO ell ep elliptic s sp u L lip z R d rp r1 hd B big uc inK weak

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_genuine_nonautonomous_tilted_graph_equation_supplies_its_own_common_four_Holder_slots_on_the_same_buffered_physical_rim
