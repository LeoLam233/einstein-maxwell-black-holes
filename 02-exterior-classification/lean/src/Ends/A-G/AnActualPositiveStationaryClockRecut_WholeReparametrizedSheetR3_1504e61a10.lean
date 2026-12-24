import C30RSeatEndsGenuineOrientedTimeSheet
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
/-- Changing only the time along the same genuine material generators keeps
all physical screen components, even when the change of time depends on
angle. Its time column gives the new oriented radical, and its own cuts
have their own stationary transverse null, which is selected from the
original metric rather than copied from a different cut. -/
theorem the_reparametrized_physical_horizon_has_the_same_positive_angular_Gram_and_a_genuine_transverse_null_on_its_own_all_time_levels
 (Q:ClassificationInput (M:=M) (S:=S))(P:ℝ→C→C)(V:ℝ×C→M)(R:ℝ×C→ℝ)
 (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ):
 let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
 let Z:=fun z:ℝ×C=>(R z,z.2);let J:=V∘Z;let dJ:=fun w=>mfderiv A STModel J w
 (∀y,P 0 y=y)→(∀s t y,P (s+t) y=P s (P t y))→
 ContMDiff A I ∞ (fun z:ℝ×C=>P z.1 z.2)→ContMDiff A STModel ∞ V→
 (∀w,Injective (D w))→(∀w,∀a b:ℝ×(ℝ×ℝ),Q.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
 (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0)→
 (∀s w,V (w.1+s,P s w.2)=Q.flow.eval s (V w))→(∀y v,v≠0→0<γ y v v)→
 ContMDiff A RModel ∞ R→(∀s t y,R (t+s,P s y)=R (t,y)+s)→
 (∀t y,∃a>0,HasDerivAt (fun u=>R (u,y)) a t)→
 ContMDiff A STModel ∞ J ∧ (∀w,Injective (dJ w)) ∧
 (∀w,∀a b:ℝ×(ℝ×ℝ),Q.g (J w) (dJ w a) (dJ w b)=γ w.2 a.2 b.2) ∧
 (∀s w,J (w.1+s,P s w.2)=Q.flow.eval s (J w)) ∧
 (∀w,Q.g (J w) (dJ w (1,0)) (Q.timeDirection (J w))<0) ∧
 ∃N:(v:ℝ×C)→TVec (J v),
   (∀v,Q.g (J v) (dJ v (1,0)) (N v)=1 ∧ (∀a:ℝ×ℝ,Q.g (J v) (dJ v (0,a)) (N v)=0) ∧
    Q.g (J v) (N v) (N v)=0 ∧ 0<Q.g (J v) (N v) (Q.timeDirection (J v))) ∧ ∀s v,Q.stationaryPhase s (J v,N v)=(J (v.1+s,P s v.2),N (v.1+s,P s v.2)):=by
 intro I A D Z J dJ p0 pg ps vs rank gram oldsign oldmove pos rs move speed
 let E:=ℝ×(ℝ×ℝ)
 let T:=fun w:ℝ×C=>mfderiv A A Z w
 have zs:ContMDiff A A ∞ Z:=rs.prodMk contMDiff_snd
 have js:ContMDiff A STModel ∞ J:=vs.comp zs
 have chain(w:ℝ×C)(u:E):dJ w u=D (Z w) (T w u):=
  mfderiv_comp_apply w (vs.mdifferentiable (by decide) (Z w)) (zs.mdifferentiable (by decide) w) u
 have snd(w:ℝ×C)(u:E):(T w u).2=u.2:=by
   change (mfderiv A A (fun z:ℝ×C=>(R z,Prod.snd z)) w u).2=_
   rw [mfderiv_prodMk (rs.mdifferentiable (by decide) w) mdifferentiableAt_snd,mfderiv_snd];rfl
 have first(w:ℝ×C):∃a:ℝ,0<a ∧ T w (1,0)=a • ((1,0):E):=by
  obtain ⟨a,ap,ds⟩:=speed w.1 w.2
  let emb:=fun t:ℝ=>(t,w.2)
  have m:MDifferentiableAt RModel A emb w.1:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have d:mfderiv RModel A emb w.1 (1:ℝ)=(1,0):=by
    change mfderiv RModel A (fun t:ℝ=>(id t,(fun _:ℝ=>w.2) t)) w.1 (1:ℝ)=_
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const];rfl
  have e:=mfderiv_comp_apply w.1 (rs.mdifferentiable (by decide) w) m (1:ℝ)
  rw [d] at e
  have raw:mfderiv A RModel R w ((1,0):E)=a:=by
    have et:mfderiv RModel RModel (R∘emb) w.1 (1:ℝ)=a:=by rw [mfderiv_eq_fderiv];exact ds.deriv
    exact e.symm.trans et
  refine ⟨a,ap,Prod.ext ?_ ?_⟩
  · change (mfderiv A A (fun z:ℝ×C=>(R z,Prod.snd z)) w ((1,0):E)).1=a*(1:ℝ)
    rw [mfderiv_prodMk (rs.mdifferentiable (by decide) w) mdifferentiableAt_snd,mul_one];exact raw
  · simpa only [Prod.smul_snd,smul_zero] using snd w ((1,0):E)
 have jr(w:ℝ×C):Injective (dJ w):=by
  obtain ⟨a,ap,dt⟩:=first w
  have ker(u:E)(hu:T w u=0):u=0:=by
    have sy:u.2=0:=(snd w u).symm.trans (congrArg Prod.snd hu)
    have dec:u=u.1 • ((1,0):E):=Prod.ext (by simp) (by simpa using sy)
    let T₀:E→L[ℝ]E:=T w
    have evaluate:T₀ u=u.1 • (a • ((1,0):E)):=calc
      T₀ u=T₀ (u.1 • ((1,0):E)):=congrArg T₀ dec
      _=u.1 • T₀ ((1,0):E):=T₀.map_smul _ _
      _=u.1 • (a • ((1,0):E)):=congrArg (fun v:E=>u.1 • v) dt
    have zero:u.1*a=0:=by
     have val:=congrArg Prod.fst (evaluate.symm.trans hu)
     change u.1*(a*(1:ℝ))=0 at val
     simpa only [mul_one] using val
    exact Prod.ext ((mul_eq_zero.mp zero).resolve_right ap.ne') sy
  intro v u h
  have t:T w v=T w u:=rank _ ((chain w v).symm.trans (h.trans (chain w u)))
  exact sub_eq_zero.mp (ker (v-u) (by rw [(T w).map_sub,t,sub_self]))
 have g(w:ℝ×C)(a b:E):Q.g (J w) (dJ w a) (dJ w b)=γ w.2 a.2 b.2:=by
  rw [chain,chain];exact (gram (Z w) _ _).trans (by rw [snd,snd])
 have act(s:ℝ)(w:ℝ×C):J (w.1+s,P s w.2)=Q.flow.eval s (J w):=by
  change V (R (w.1+s,P s w.2),P s w.2)=Q.flow.eval s (V (Z w))
  rw [move];exact oldmove s (Z w)
 have sig(w:ℝ×C):Q.g (J w) (dJ w (1,0)) (Q.timeDirection (J w))<0:=by
  obtain ⟨a,ap,dt⟩:=first w
  let D₀:E→L[ℝ]SpaceTimeModel:=D (Z w)
  let g₀:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=Q.g (J w)
  have dcol: dJ w ((1,0):E)=a • D₀ ((1,0):E):=
   (chain w ((1,0):E)).trans ((congrArg D₀ dt).trans (D₀.map_smul _ _))
  change g₀ (dJ w ((1,0):E)) (Q.timeDirection (J w))<0
  rw [dcol,g₀.map_smul]
  change a * (g₀ (D₀ ((1,0):E)) (Q.timeDirection (J w)))<0
  exact mul_neg_of_pos_of_neg ap (oldsign (Z w))
 have pp(s:ℝ):ContMDiff I I ∞ (P s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
 obtain ⟨N,props,retain⟩:=genuine_stationary_spacetime_time_translation_and_angular_motion_transport_the_whole_unique_transverse_light_normal_of_the_true_clock_cuts Q P J id γ p0 pg pp js act g pos sig
 exact ⟨js,jr,g,act,sig,N,(fun v=>⟨(props v).1,(props v).2.1,(props v).2.2.1,(props v).2.2.2.1⟩),retain⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_reparametrized_physical_horizon_has_the_same_positive_angular_Gram_and_a_genuine_transverse_null_on_its_own_all_time_levels
