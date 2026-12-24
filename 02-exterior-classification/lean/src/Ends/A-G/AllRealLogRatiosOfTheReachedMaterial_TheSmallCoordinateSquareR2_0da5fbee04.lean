import C30RSeatEndsTheActualFixedAngularPeriodPropagatesThePhysicalLogarithmicComparisonItsChronologyAndTheSameBalancedSpacetimeReadingFromOneFiniteStripToEveryHeightR2
import C30RSeatEndsTheOriginalDegreeSectionItselfHasOneBalancedReferenceOnItsEntirePartlyMissingComponentAndEveryPositiveEventInItsRealNormalTubeIsAnActualTranslateWithItsUnboundedLogarithmicTime
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
/-- An arbitrary real cut height is permitted. The comparison strip
is the actual bounded normal log modulo the fixed physical period:
only its inverse image in the (balanced normal, labelled angle)
product must shrink to zero. No bound on the cut time is inferred. -/
theorem the_true_signed_middle_logarithm_is_everywhere_the_stationary_orbit_of_the_same_whole_component_balanced_zero_time_reference_near_each_registered_middle_angle
 (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C](F:StationaryFlow C)(G J:Ω×C→M)
 (κ T a d:ℝ)(gt:1<a)(kp:0<κ)(tim:Real.log a/κ=T)(dp:0<d)(fixed:∀y,F.eval T y=y)
 (each:∀n∈truePositiveNormalSquare d,∀x:C,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
       0<r ∧ r<d ∧ G (n,x)=H.flow.eval t (G ((r,r),F.eval (-t) x)))
 (y:C)(period:∀ᶠ x:C in 𝓝 y,∀u v:ℝ,J ((a*u,a⁻¹*v),x)=H.flow.eval T (J ((u,v),x)))
 (localRead:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→G z=J z):
  ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→∀t:ℝ,
   J ((z.1*Real.exp t,z.1*Real.exp (-t)),z.2)=H.flow.eval (t/κ) (G ((z.1,z.1),F.eval (-(t/κ)) z.2)):=by
 let L:=Real.log a
 have lp:0<L:=Real.log_pos gt
 have ap:0<a:=zero_lt_one.trans gt
 have ep:Real.exp L=a:=Real.exp_log ap
 have negFixed(x:C):F.eval (-T) x=x:=by
   calc
     F.eval (-T) x=F.eval (-T) (F.eval T x):=congrArg (F.eval (-T)) (fixed x).symm
     _=x:=by rw [←F.add,neg_add_cancel,F.zero]
 let Good:Set (Ω×C):={z|0<z.1.1→0<z.1.2→G z=J z}
 have rg:Good∈𝓝 ((0:Ω),y):=localRead
 obtain ⟨U,uN,V,vN,box⟩:=mem_nhds_prod_iff.mp rg
 obtain ⟨ε,ep',ball⟩:=Metric.mem_nhds_iff.mp uN
 let h:=min d ε
 have hp:0<h:=lt_min dp ep'
 have small:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.1<h/a:=(continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds (div_pos hp ap))
 have angle:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.2∈V:=(continuous_snd.tendsto ((0:ℝ),y)).eventually vN
 have per:∀ᶠ z:ℝ×C in 𝓝 (0,y),∀u v:ℝ,J ((a*u,a⁻¹*v),z.2)=H.flow.eval T (J ((u,v),z.2)):=(continuous_snd.tendsto ((0:ℝ),y)).eventually period
 filter_upwards [small,angle,per] with z sz inV law
 intro rp
 let r:=z.1;let x:=z.2
 have rh:r*a<h:=(lt_div_iff₀ ap).mp sz
 let curves:=fun t:ℝ=>J ((r*Real.exp t,r*Real.exp (-t)),x)
 let orbit:=fun t:ℝ=>H.flow.eval (t/κ) (G ((r,r),F.eval (-(t/κ)) x))
 have cyc(t:ℝ):curves (t+L)=H.flow.eval T (curves t):=by
   change J ((r*Real.exp (t+L),r*Real.exp (-(t+L))),x)=_
   have ea:r*Real.exp (t+L)=a*(r*Real.exp t):=by rw [Real.exp_add,ep];ring
   have eb:r*Real.exp (-(t+L))=a⁻¹*(r*Real.exp (-t)):=by rw [neg_add,Real.exp_add,Real.exp_neg L,ep];ring
   rw [ea,eb];exact law _ _
 have adv(t:ℝ):orbit (t+L)=H.flow.eval T (orbit t):=by
   have read:(t+L)/κ=t/κ+T:=by rw [add_div,tim]
   have ta:F.eval (-(t/κ+T)) x=F.eval (-(t/κ)) x:=by rw [neg_add,F.add,negFixed]
   change H.flow.eval ((t+L)/κ) (G ((r,r),F.eval (-((t+L)/κ)) x))=_
   rw [read,ta,add_comm (t/κ) T,H.flow.add]
 have base(t:ℝ)(it:t∈Icc 0 L):curves t=orbit t:=by
   let n:Ω:=(r*Real.exp t,r*Real.exp (-t))
   have aa:0<n.1:=mul_pos rp (Real.exp_pos _)
   have bb:0<n.2:=mul_pos rp (Real.exp_pos _)
   have Lt:Real.exp t≤a:=ep ▸ Real.exp_le_exp.mpr it.2
   have Ls:Real.exp (-t)≤a:=ep ▸ Real.exp_le_exp.mpr (by linarith [it.1])
   have al:n.1<h:=(mul_le_mul_of_nonneg_left Lt rp.le).trans_lt rh
   have bl:n.2<h:=(mul_le_mul_of_nonneg_left Ls rp.le).trans_lt rh
   have nGood:n∈truePositiveNormalSquare d:=⟨⟨aa,al.trans_le (min_le_left _ _)⟩,bb,bl.trans_le (min_le_left _ _)⟩
   have inU:n∈U:=by
     apply ball;rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
     simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos aa,abs_of_pos bb] using And.intro (al.trans_le (min_le_right d ε)) (bl.trans_le (min_le_right d ε))
   have matchG:G (n,x)=J (n,x):=(show (n,x)∈Good from box ⟨inU,inV⟩) aa bb
   have prod:n.1*n.2=r^2:=by
     change (r*Real.exp t)*(r*Real.exp (-t))=_
     rw [Real.exp_neg];field_simp
   have ratio:n.1/r=Real.exp t:=by change r*Real.exp t/r=_;rw [mul_comm r, mul_div_assoc, div_self (show r≠0 from rp.ne'),mul_one]
   have eq:=(each n nGood x).2.2
   change G (n,x)=H.flow.eval (Real.log (n.1/Real.sqrt (n.1*n.2))/κ) (G ((Real.sqrt (n.1*n.2),Real.sqrt (n.1*n.2)),F.eval (-(Real.log (n.1/Real.sqrt (n.1*n.2))/κ)) x)) at eq
   rw [prod,Real.sqrt_sq rp.le,ratio,Real.log_exp] at eq
   exact matchG.symm.trans eq
 exact the_same_stationary_log_reading_on_one_true_period_strip_extends_to_all_real_logarithmic_heights H T L lp curves orbit cyc adv base
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_middle_logarithm_is_everywhere_the_stationary_orbit_of_the_same_whole_component_balanced_zero_time_reference_near_each_registered_middle_angle
