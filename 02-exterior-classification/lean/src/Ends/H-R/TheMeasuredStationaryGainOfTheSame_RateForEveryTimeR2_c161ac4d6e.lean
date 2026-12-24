import C30RSeatEndsOneMeanOverTheActualAngularReturnStraightensTheGenuineMovingNormalScaleForEveryStationaryTimeWithoutASelectedAngularOrigin
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- Time averaging is in the *one* actual normal line, with the angular
point moving by P.  The angular surface is not presupposed a sphere and
the chosen continuous normalized frame is the original positive frame
multiplied by its own measured scalar. -/
theorem one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component
    {C:Type*}[TopologicalSpace C](P:ℝ→C→C)(g:ℝ→C→ℝ)(continuousGain:Continuous (fun z:ℝ×C=>g z.1 z.2))
    (gp:∀t y,0<g t y)(sum:∀s t y,g (s+t) y=g t y*g s (P t y))
    (T a:ℝ)(tp:0<T)(price:∀y,g T y=a):
    let κ:=Real.log a/T
    let w:=fun y:C=>(∫t in (0:ℝ)..T,Real.log (g t y))/T
    Continuous w ∧ ∀s y,g s y*Real.exp (w (P s y)-w y)=Real.exp (κ*s):=by
  intro κ w
  let b:=fun t y=>Real.log (g t y)
  have bs:Continuous (fun z:ℝ×C=>b z.1 z.2):=continuousGain.log (fun z=>(gp _ _).ne')
  have add(s t:ℝ)(x:C):b (s+t) x=b s x+b t (P s x):=by change Real.log (g (s+t) x)=_;rw [show s+t=t+s by ring,sum t s,Real.log_mul (gp _ _).ne' (gp _ _).ne']
  have fixed(y:C):b T y=κ*T:=by change Real.log (g T y)=_;rw [price y];dsimp only [κ];field_simp
  have joint:Continuous (Function.uncurry (fun (y:C)(t:ℝ)=>b t y)):=bs.comp continuous_swap
  constructor
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) joint 0 T).div_const T
  · intro s x
    have bc(y:C):Continuous (fun t:ℝ=>b t y):=bs.comp (continuous_id.prodMk continuous_const)
    let f:=fun t:ℝ=>b t x
    let A:=fun t:ℝ=>∫r in (0:ℝ)..t,f r
    have fc:Continuous f:=bc x
    have shift(t h:ℝ):(∫r in (0:ℝ)..h,f (r+t))=∫r in t..t+h,f r:=by
      simpa only [zero_add,add_comm h t] using intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=h) f t
    have adj(t h:ℝ):A t+(∫r in (0:ℝ)..h,f (r+t))=A (t+h):=by
      rw [shift];exact intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable ..) (fc.intervalIntegrable ..)
    have clock:(∫r in (0:ℝ)..s,f (r+T))=A s+s*(κ*T):=by
      calc
        _=∫r in (0:ℝ)..s,f r+κ*T:=by
          apply intervalIntegral.integral_congr
          intro r _;exact (add r T x).trans (congrArg (fun u:ℝ=>f r+u) (fixed (P r x)))
        _=_:=by rw [intervalIntegral.integral_add (fc.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have move:(∫r in (0:ℝ)..T,f (r+s))=T*b s x+∫r in (0:ℝ)..T,b r (P s x):=by
      calc
        _=∫r in (0:ℝ)..T,b s x+b r (P s x):=by
          apply intervalIntegral.integral_congr
          intro r _;exact (congrArg f (add_comm r s)).trans (add s r x)
        _=_:=by rw [intervalIntegral.integral_add intervalIntegrable_const ((bc _).intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have h:=adj T s
    have h₂:=adj s T
    rw [clock,add_comm T s] at h
    rw [move] at h₂
    have ht:b s x+w (P s x)-w x=κ*s:=by
      change b s x+(∫r in (0:ℝ)..T,b r (P s x))/T-A T/T=κ*s
      field_simp [tp.ne'];nlinarith only [h,h₂]
    calc
      g s x*Real.exp (w (P s x)-w x)=Real.exp (b s x+(w (P s x)-w x)):=by rw [Real.exp_add,Real.exp_log (gp _ _)]
      _=Real.exp (κ*s):=congrArg Real.exp (by linarith only [ht])
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component
