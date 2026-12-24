import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius

namespace EMClassification.C30RSeatEnds
open Set Filter Function Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)

def c30rTod6MovingTrueRindlerSpace (t:P→ℝ)(p:P):P:=(p.1 * Real.cosh (t p),p.2)
def c30rTod6MovingTrueRindlerTime (t:P→ℝ)(p:P):ℝ:=p.1 * Real.sinh (t p)

private theorem tod6_actual_positive_implicit_graph_has_the_two_null_derivative_reads
 (t v:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p)(dv:DifferentiableAt ℝ v (c30rTod6MovingTrueRindlerSpace t p))
 (same:(v∘c30rTod6MovingTrueRindlerSpace t)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t):
 ∀e:P,fderiv ℝ v (c30rTod6MovingTrueRindlerSpace t p)
   (e.1*Real.cosh (t p)+p.1*Real.sinh (t p)*(fderiv ℝ t p e),e.2)=
   e.1*Real.sinh (t p)+p.1*Real.cosh (t p)*(fderiv ℝ t p e):=by
 let fr:P→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ Ω
 let fa:P→L[ℝ]Ω:=ContinuousLinearMap.snd ℝ ℝ Ω
 let X:P→ℝ:=fun q=>q.1*Real.cosh (t q)
 let T:=c30rTod6MovingTrueRindlerTime t
 let R:=c30rTod6MovingTrueRindlerSpace t
 let dx:P→L[ℝ]ℝ:=fr p • Real.sinh (t p) • fderiv ℝ t p + Real.cosh (t p) • fr
 let dh:P→L[ℝ]ℝ:=fr p • Real.cosh (t p) • fderiv ℝ t p + Real.sinh (t p) • fr
 have xc:HasFDerivAt X dx p:=fr.hasFDerivAt.mul ((Real.hasDerivAt_cosh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have hc:HasFDerivAt T dh p:=fr.hasFDerivAt.mul ((Real.hasDerivAt_sinh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have rc:HasFDerivAt R (dx.prod fa) p:=xc.prodMk fa.hasFDerivAt
 have lhs:=dv.hasFDerivAt.comp p rc
 have eq:(fderiv ℝ v (R p)).comp (dx.prod fa)=dh:=lhs.unique (hc.congr_of_eventuallyEq same)
 intro e
 have read:=congrArg (fun u:P→L[ℝ]ℝ=>u e) eq
 change (fderiv ℝ v (R p)) (dx e,fa e)=dh e at read
 simpa [dx,dh,fr,fa,mul_comm,mul_assoc,mul_left_comm,add_comm] using read

private theorem tod6_true_positive_observer_slope_in_the_regular_frame
 (t v:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p)(dv:DifferentiableAt ℝ v (c30rTod6MovingTrueRindlerSpace t p))
 (same:(v∘c30rTod6MovingTrueRindlerSpace t)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t):
 let e₀:P:=(1,0)
 let c:=Real.cosh (t p)
 let s:=Real.sinh (t p)
 let a:=fderiv ℝ t p
 let A:=c+p.1*s*(a e₀)
 let B:=s+p.1*c*(a e₀)
 let d:=fderiv ℝ v (c30rTod6MovingTrueRindlerSpace t p)
 A≠0→∀e:P,d e=(e.1-p.1*s*(a (0,e.2)))*(B/A)+p.1*c*(a (0,e.2)):=by
 intro e₀ c s a A B d hp e
 have both:=tod6_actual_positive_implicit_graph_has_the_two_null_derivative_reads t v p dt dv same
 have n: d (A,0)=B:=by
   have h:=both e₀
   change d (1*c+p.1*s*(a e₀),0)=1*s+p.1*c*(a e₀) at h
   simpa only [one_mul] using h
 have col:d e₀=B/A:=by
   have ar:(A,(0:Ω))=A • e₀:=by ext <;> simp [e₀]
   rw [ar,map_smul,smul_eq_mul] at n
   exact (eq_div_iff hp).2 ((mul_comm _ _).trans n)
 let w:P:=(0,e.2)
 have ang:d (p.1*s*(a w),e.2)=p.1*c*(a w):=by
   have h:=both w
   change d (0*c+p.1*s*(a w),e.2)=0*s+p.1*c*(a w) at h
   simpa only [zero_mul,zero_add] using h
 have split:e=(e.1-p.1*s*(a w)) • e₀+(p.1*s*(a w),e.2):=by
   apply Prod.ext
   · change e.1=(e.1-p.1*s*(a w))*1+_;ring
   · change e.2=(e.1-p.1*s*(a w)) • (0:Ω)+e.2;simp
 calc d e=d ((e.1-p.1*s*(a w)) • e₀+(p.1*s*(a w),e.2)):=congrArg d split
      _=_:=by rw [map_add,map_smul,smul_eq_mul,col,ang]

/-- At a fixed strictly positive physical radius, even when the angle or
radial sample moves, the true radial Jacobian is nonzero at the limit.
Thus convergence of the old roof and its three first jets is already
convergence of the actual regular height and all its derivatives. The
normal derivatives of the *reflected* observers are not extra data. -/
theorem c30rTod6_the_original_moving_positive_spacelike_meridians_give_their_true_regular_events_and_all_first_slopes_at_the_same_cut_without_independent_regularity_of_the_regraphs
 (t v:ℕ→P→ℝ)(t₀ v₀:P→ℝ)(q:ℕ→P)(p:P)
 (points:Tendsto q atTop (𝓝 p))(values:Tendsto (fun j=>t j (q j)) atTop (𝓝 (t₀ p)))
 (slopes:∀e:P,Tendsto (fun j=>fderiv ℝ (t j) (q j) e) atTop (𝓝 (fderiv ℝ t₀ p e)))
 (pos:0<Real.cosh (t₀ p)+p.1*Real.sinh (t₀ p)*(fderiv ℝ t₀ p (1,0)))
 (ready:∀ᶠ j in atTop,DifferentiableAt ℝ (t j) (q j) ∧
   DifferentiableAt ℝ (v j) (c30rTod6MovingTrueRindlerSpace (t j) (q j)) ∧
   ((v j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (q j)]c30rTod6MovingTrueRindlerTime (t j))
 (dt:DifferentiableAt ℝ t₀ p)(dv:DifferentiableAt ℝ v₀ (c30rTod6MovingTrueRindlerSpace t₀ p))
 (same:(v₀∘c30rTod6MovingTrueRindlerSpace t₀)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t₀):
 let R:=fun j=>c30rTod6MovingTrueRindlerSpace (t j) (q j)
 let r:=c30rTod6MovingTrueRindlerSpace t₀ p
 Tendsto R atTop (𝓝 r) ∧ Tendsto (fun j=>v j (R j)) atTop (𝓝 (v₀ r)) ∧
 ∀e:P,Tendsto (fun j=>fderiv ℝ (v j) (R j) e) atTop (𝓝 (fderiv ℝ v₀ r e)):=by
 intro R r
 let e₀:P:=(1,0)
 let a:=fun n=>Real.cosh (t n (q n))+(q n).1*Real.sinh (t n (q n))*(fderiv ℝ (t n) (q n) e₀)
 let b:=fun n=>Real.sinh (t n (q n))+(q n).1*Real.cosh (t n (q n))*(fderiv ℝ (t n) (q n) e₀)
 let A:=Real.cosh (t₀ p)+p.1*Real.sinh (t₀ p)*(fderiv ℝ t₀ p e₀)
 let B:=Real.sinh (t₀ p)+p.1*Real.cosh (t₀ p)*(fderiv ℝ t₀ p e₀)
 have cf: Tendsto (fun j=>Real.cosh (t j (q j))) atTop (𝓝 (Real.cosh (t₀ p))):=Real.continuous_cosh.continuousAt.tendsto.comp values
 have sf: Tendsto (fun j=>Real.sinh (t j (q j))) atTop (𝓝 (Real.sinh (t₀ p))):=Real.continuous_sinh.continuousAt.tendsto.comp values
 have rho:Tendsto (fun j=>(q j).1) atTop (𝓝 p.1):=continuous_fst.continuousAt.tendsto.comp points
 have angle:Tendsto (fun j=>(q j).2) atTop (𝓝 p.2):=continuous_snd.continuousAt.tendsto.comp points
 have ac:Tendsto a atTop (𝓝 A):=cf.add ((rho.mul sf).mul (slopes e₀))
 have bc:Tendsto b atTop (𝓝 B):=sf.add ((rho.mul cf).mul (slopes e₀))
 have non:∀ᶠ j in atTop,0<a j:=ac.eventually (Ioi_mem_nhds pos)
 have time:Tendsto (fun j=>v j (R j)) atTop (𝓝 (v₀ r)):=by
   rw [show v₀ r=p.1*Real.sinh (t₀ p) from same.self_of_nhds]
   apply (rho.mul sf).congr'
   filter_upwards [ready] with j jr
   exact jr.2.2.self_of_nhds.symm
 refine ⟨(rho.mul cf).prodMk_nhds angle,time,?_⟩
 intro e
 let w:P:=(0,e.2)
 have base:=tod6_true_positive_observer_slope_in_the_regular_frame t₀ v₀ p dt dv same pos.ne' e
 rw [base]
 have cs:Tendsto (fun j=>(e.1-(q j).1*Real.sinh (t j (q j))*(fderiv ℝ (t j) (q j) w))*(b j/a j)+
    (q j).1*Real.cosh (t j (q j))*(fderiv ℝ (t j) (q j) w)) atTop
   (𝓝 ((e.1-p.1*Real.sinh (t₀ p)*(fderiv ℝ t₀ p w))*(B/A)+p.1*Real.cosh (t₀ p)*(fderiv ℝ t₀ p w))):=
   ((tendsto_const_nhds.sub ((rho.mul sf).mul (slopes w))).mul (bc.div ac pos.ne')).add ((rho.mul cf).mul (slopes w))
 apply cs.congr'
 filter_upwards [ready,non] with j jr nj
 exact (tod6_true_positive_observer_slope_in_the_regular_frame (t j) (v j) (q j) jr.1 jr.2.1 jr.2.2 nj.ne' e).symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_moving_positive_spacelike_meridians_give_their_true_regular_events_and_all_first_slopes_at_the_same_cut_without_independent_regularity_of_the_regraphs
