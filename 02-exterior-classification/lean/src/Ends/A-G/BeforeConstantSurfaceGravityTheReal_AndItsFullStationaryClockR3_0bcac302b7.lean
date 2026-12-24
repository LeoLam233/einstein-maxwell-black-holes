import C30RSeatEndsFiniteStationaryAveragingMakesTheSameMovingBoostStrict
import C30RSeatEndsSmoothFibreCoordinates
import C30RSeatEndsFiberTimeChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Function Filter Metric Topology MeasureTheory
open scoped Manifold Topology ContDiff Interval
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0
/-- A positive *nonconstant* normal drift already gives an honest balanced
reference cut. The whole log-normal flow is a smooth product with its original
moving angles; the inverse is the actual stationary time and subtracts it from
the original angle flow. This makes the branch-count argument independent of
the stronger constant-surface-gravity normalization of the full model. -/
theorem one_advance_of_a_genuine_smooth_normal_cocycle_gives_one_true_stationary_product_of_the_entire_unbounded_log_normal_line_and_its_actual_moving_angular_surface
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (P:ℝ→X→X)(b:ℝ→X→ℝ)
    (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×X=>P z.1 z.2))
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ (fun z:ℝ×X=>b z.1 z.2))
    (p0:∀x,P 0 x=x)(group:∀t s x,P (t+s) x=P t (P s x))
    (b0:∀x,b 0 x=0)(sum:∀s t x,b (s+t) x=b s x+b t (P s x))
    (advance:∃T>0,∀x,1<b T x):
    let I:=𝓘(ℝ,ℝ×ℝ);let J:=RModel.prod I
    ∃w:X→ℝ,ContMDiff I RModel ∞ w ∧
      let B:=fun (t:ℝ)(x:X)=>b t x+w x-w (P t x)
      ∃(E:(ℝ×X)≃ₜ(ℝ×X))(τ:ℝ×X→ℝ),ContMDiff J J ∞ E ∧ ContMDiff J J ∞ E.symm ∧
        ContMDiff J RModel ∞ τ ∧ (∀t x,E (t,x)=(B t x,P t x)) ∧
        (∀l y,E.symm (l,y)=(τ (l,y),P (-τ (l,y)) y)) ∧
        (∀s l y,τ (l+B s y,P s y)=τ (l,y)+s) ∧
        ∃L>0,∀r z:ℝ,∀y:X,r≤z→0≤τ (z,y)-τ (r,y) ∧ τ (z,y)-τ (r,y)≤L*(z-r):=by
  classical
  intro I J
  obtain ⟨T,w,tp,ws,_,gain⟩:=one_finite_advance_of_the_actual_smooth_additive_normal_boost_on_its_own_angular_surface_pays_a_smooth_reciprocal_gauge_and_an_exact_uniform_positive_all_time_speed P b bs sum advance
  refine ⟨w,ws,?_⟩
  intro B
  have grp(t s:ℝ)(x:X):B (t+s) x=B t x+B s (P t x):=by
    dsimp only [B]
    have gp:P (t+s) x=P s (P t x):=by rw [add_comm t s,group]
    rw [sum,gp]
    ring
  have bz(x:X):B 0 x=0:=by simp only [B,b0,p0,zero_add,sub_self]
  have left(t:ℝ)(x:X):P (-t) (P t x)=x:=by rw [←group,neg_add_cancel,p0]
  have right(t:ℝ)(x:X):P t (P (-t) x)=x:=by rw [←group,add_neg_cancel,p0]
  have Bs:ContMDiff J RModel ∞ (fun z:ℝ×X=>B z.1 z.2):=(bs.add (ws.comp contMDiff_snd)).sub (ws.comp ps)
  let U:=fun z:ℝ×X=> -(B (-z.1) z.2)
  have ns:ContMDiff J J ∞ (fun z:ℝ×X=>(-z.1,z.2)):=contMDiff_fst.neg.prodMk contMDiff_snd
  have us:ContMDiff J RModel ∞ U:=(Bs.comp ns).neg
  have U0(x:X):U (0,x)=0:=by simp only [U,neg_zero,bz]
  have ub(t:ℝ)(x:X):U (t,P t x)=B t x:=by
    change -(B (-t) (P t x))=B t x
    have z:=grp t (-t) x;rw [add_neg_cancel,bz] at z;linarith
  let c:=1/T
  have cp:0<c:=one_div_pos.mpr tp
  let s:=fun (t:ℝ)(x:X)=>b T (P (-t) x)/T
  have dv (x:X)(t:ℝ): HasDerivAt (fun u:ℝ=>U (u,x)) (s t x) t:=by
    change HasDerivAt (fun u:ℝ=> - B (-u) x) _ _
    have der:HasDerivAt (fun u:ℝ=>B u x) (s t x) (-t):=(gain x (-t)).1
    have calcD := (der.comp t (hasDerivAt_neg t)).neg
    change HasDerivAt (fun v:ℝ => -B (-v) x) (-(s t x * (-1))) t at calcD
    simpa only [mul_neg_one, neg_neg] using calcD
  have sp(x:X)(t:ℝ):c<s t x:=(gain x (-t)).2
  have mono (x:X):StrictMono (fun t:ℝ=>U (t,x)-c*t):=by
    have d(t:ℝ):HasDerivAt (fun v:ℝ=>U (v,x)-c*v) (s t x-c) t:=by
      have calcD := (dv x t).sub ((hasDerivAt_id' t).const_mul c)
      change HasDerivAt (fun v:ℝ => U (v,x)-c*v) (s t x - c*1) t at calcD
      simpa only [mul_one] using calcD
    have z:=strictMonoOn_of_deriv_pos (convex_univ (𝕜:=ℝ) (E:=ℝ))
      (f:=fun t:ℝ=>U (t,x)-c*t) (fun t _=>(d t).continuousAt.continuousWithinAt)
      (fun t _=>by rw [(d t).deriv];exact sub_pos.mpr (sp x t))
    exact fun a b ab=>z (mem_univ a) (mem_univ b) ab
  have strict(x:X):StrictMono (fun t:ℝ=>U (t,x)):=by
    intro a b ab
    have h:=mono x ab;dsimp only at h
    linarith [mul_lt_mul_of_pos_left ab cp]
  have onto(x:X)(r:ℝ):∃t:ℝ,U (t,x)=r:=by
    let a:ℝ:=(|r|+1)/c
    have ap:0<a:=div_pos (by positivity) cp
    have ca:c*a=|r|+1:=by dsimp only [a];field_simp
    have l : U (-a,x)-c*(-a) ≤ U (0,x)-c*0 :=
      (mono x).monotone (show -a≤0 by linarith)
    have h : U (0,x)-c*0 ≤ U (a,x)-c*a := (mono x).monotone ap.le
    rw [U0,mul_zero,sub_zero,mul_neg,ca] at l
    rw [U0,mul_zero,sub_zero,ca] at h
    have hit:r∈Icc (U (-a,x)) (U (a,x)):=⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩
    obtain ⟨t,_,value⟩:=intermediate_value_Icc (a:=-a) (b:=a) (by linarith) (f:=fun t:ℝ=>U (t,x))
      (fun t _=>(dv x t).continuousAt.continuousWithinAt) hit
    exact ⟨t,value⟩
  obtain ⟨L,row,tag⟩:=open_swept_fibres_and_their_strictly_ordered_shared_time_form_an_actual_joint_homeomorphism
     (univ:Set (ℝ×X)) isOpen_univ U us.continuous.continuousOn (fun x=> (strict x).strictMonoOn _) (fun x r=>by obtain ⟨t,ht⟩:=onto x r; exact ⟨t,mem_univ _,ht⟩)
  let τ:=fun z:ℝ×X=>(L.symm z).val.1
  obtain ⟨ts,_,val,rev,_⟩:=one_attained_sheet_clock_supplies_its_own_joint_smooth_affine_radius_and_smooth_moving_zero_section
    (univ:Set (ℝ×X)) U P (fun _ w=>w) (fun z _=>us z) (fun x t _=>⟨s t x,cp.trans (sp x t),dv x t⟩) L row tag
  have ut(r:ℝ)(y:X):U (τ (r,y),y)=r:=(val r y).2
  have Tt(t:ℝ)(x:X):τ (B t x,P t x)=t:=by rw [←ub];exact rev (t,P t x) (mem_univ _)
  let E:(ℝ×X)≃ₜ(ℝ×X):={
    toFun:=fun z=>(B z.1 z.2,P z.1 z.2)
    invFun:=fun z=>(τ z,P (-(τ z)) z.2)
    left_inv:=by
      rintro ⟨t,x⟩
      change (τ (B t x,P t x),P (-τ (B t x,P t x)) (P t x))=(t,x)
      rw [Tt,left]
    right_inv:=by
      rintro ⟨r,y⟩
      let t:=τ (r,y)
      change (B t (P (-t) y),P t (P (-t) y))=(r,y)
      apply Prod.ext
      · change B t (P (-t) y)=r
        rw [←ub,right];exact ut r y
      · exact right t y
    continuous_toFun:=(Bs.prodMk ps).continuous
    continuous_invFun:=(ts.prodMk (ps.comp (ts.neg.prodMk contMDiff_snd))).continuous }
  refine ⟨E,τ,Bs.prodMk ps,ts.prodMk (ps.comp (ts.neg.prodMk contMDiff_snd)),ts,fun _ _=>rfl,fun _ _=>rfl,?_,?_⟩
  · intro a l y;let t:=τ (l,y);let x:=P (-t) y
    have atp:P t x=y:=right t y
    have atb:B t x=l:=by rw [←ub,atp];exact ut l y
    have target:P (t+a) x=P a y:=by rw [add_comm t a,group,atp]
    have radial:B (t+a) x=l+B a y:=by rw [grp,atb,atp]
    simpa only [target,radial] using Tt (t+a) x
  · refine ⟨T,tp,?_⟩
    intro r z y rz
    have order:τ (r,y)≤τ (z,y):=by
      by_contra! bad
      have no : U (τ (z,y),y) < U (τ (r,y),y) := strict y bad
      rw [ut,ut] at no
      exact (not_lt_of_ge rz) no
    refine ⟨sub_nonneg.mpr order,?_⟩
    have h:U (τ (r,y),y)-c*τ (r,y)≤U (τ (z,y),y)-c*τ (z,y):=(mono y).monotone order
    rw [ut,ut] at h
    have range:c*(τ (z,y)-τ (r,y))≤z-r:=by linarith
    have Tc:T*c=1:=by dsimp only [c];field_simp
    calc τ (z,y)-τ (r,y)=T*(c*(τ (z,y)-τ (r,y))):=by rw [←mul_assoc,Tc,one_mul]
         _ ≤ T*(z-r):=mul_le_mul_of_nonneg_left range tp.le
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_advance_of_a_genuine_smooth_normal_cocycle_gives_one_true_stationary_product_of_the_entire_unbounded_log_normal_line_and_its_actual_moving_angular_surface
