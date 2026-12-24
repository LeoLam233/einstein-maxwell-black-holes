import C30RSeatEndsSheetAverage
import Mathlib.Analysis.Calculus.ParametricIntegral
open Set Filter Function Topology MeasureTheory Metric
open scoped ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

def smoothRenormalizedFibreTime (h α β:ℝ→ℝ)(r:ℝ):ℝ:=
  ∫s:ℝ,h (α s*r+β s)-clipAtPhysicalRadius 1 s

/-- Differentiate the actual renormalized whole-time integral with only
continuous time coefficients. The true positive derivative is the
integral of (deriv h)(physical affine reading) times the actual positive
linear speed of that reading. Local uniform exit is needed only near
the position being differentiated. -/
theorem the_true_regularized_sheet_time_has_its_positive_derivative_on_the_whole_attained_affine_fibre
    (h α β:ℝ→ℝ)(hs:ContDiff ℝ ∞ h)(mon:Monotone h)(hc:Continuous (deriv h))(hz:0<deriv h 0)
    (ac:Continuous α)(bc:Continuous β)(positive:∀s,0<α s)
    (δ:ℝ)(low:∀r,r≤ -δ→h r=0)(high:∀r,δ≤r→h r=1)
    (r₀:ℝ)(q:ℝ)(cross:α q*r₀+β q=0)
    (T:ℝ)(tp:1≤T)
    (strip:∀ᶠ r:ℝ in 𝓝 r₀,(∀s,T≤s→δ<α s*r+β s) ∧ ∀s,s≤ -T→α s*r+β s< -δ):
    let D:=fun s:ℝ=>deriv h (α s*r₀+β s)*α s
    Integrable D ∧ 0<(∫s:ℝ,D s) ∧ HasDerivAt (smoothRenormalizedFibreTime h α β) (∫s:ℝ,D s) r₀:=by
  intro D
  let K:=Icc (-T) T
  let f:=fun r s:ℝ=>h (α s*r+β s)-clipAtPhysicalRadius 1 s
  let g:=fun r s:ℝ=>deriv h (α s*r+β s)*α s
  have cf(r:ℝ):Continuous (f r):=(hs.continuous.comp ((ac.mul continuous_const).add bc)).sub (physical_radius_clip_continuous 1)
  have cg:Continuous (Function.uncurry g):=(hc.comp (((ac.comp continuous_snd).mul continuous_fst).add (bc.comp continuous_snd))).mul (ac.comp continuous_snd)
  have atD:Continuous D:=cg.comp (continuous_const.prodMk continuous_id)
  have idf(s:ℝ)(r:ℝ):HasDerivAt (fun x=>f x s) (g r s) r:=by
    have orig:HasDerivAt (fun x:ℝ=>α s*x+β s) (α s) r:=by simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (α s)).add_const (β s))
    exact (((hs.differentiable (by simp)).differentiableAt.hasDerivAt.comp r orig).sub_const _)
  have vanish(r:ℝ)(m:r< -δ ∨ δ<r):deriv h r=0:=by
    rcases m with l|u
    · have eq:h=ᶠ[𝓝 r]fun _:ℝ=>0:=by filter_upwards [Iio_mem_nhds l] with z hz; exact low _ hz.le
      rw [eq.deriv_eq,deriv_const]
    · have eq:h=ᶠ[𝓝 r]fun _:ℝ=>1:=by filter_upwards [Ioi_mem_nhds u] with z hz; exact high _ hz.le
      rw [eq.deriv_eq,deriv_const]
  have out(s:ℝ)(no:s∉K):s≤ -T ∨ T≤s:=by by_contra! w;exact no ⟨w.1.le,w.2.le⟩
  obtain ⟨ε,ep,near⟩:=Metric.mem_nhds_iff.mp strip
  let N:=ball r₀ (ε/2);let I:=closedBall r₀ (ε/2)
  have n:N∈𝓝 r₀:=ball_mem_nhds _ (half_pos ep)
  have ins(x:ℝ)(hx:x∈N):x∈ball r₀ ε:=mem_ball.mpr ((mem_ball.mp hx).trans (half_lt_self ep))
  have usable(r:ℝ)(hr:r∈N):∀s:ℝ,s∉K→g r s=0:=by
    intro s excluded
    have pair:=near (ins r hr)
    have opposite: α s*r+β s< -δ ∨ δ<α s*r+β s:=(out _ excluded).elim (fun t=>Or.inl (pair.2 s t)) (fun t=>Or.inr (pair.1 s t))
    change deriv h _*_=0
    rw [vanish _ opposite,zero_mul]
  have fin:Integrable (f r₀):=by
    have hit:=strip.self_of_nhds
    have restricted:Integrable (K.indicator (f r₀)):=(integrable_indicator_iff measurableSet_Icc).mpr ((cf r₀).continuousOn.integrableOn_compact isCompact_Icc)
    apply restricted.congr
    filter_upwards with s
    by_cases inside:s∈K
    · exact indicator_of_mem inside _
    · rw [indicator_of_notMem inside];symm
      rcases out _ inside with lo|hi
      · simp only [f,low _ (hit.2 s lo).le,clip_zero_below 1 zero_lt_one (by linarith :s≤ -1),sub_self]
      · simp only [f,high _ (hit.1 s hi).le,clip_one_above 1 zero_lt_one (tp.trans hi),sub_self]
  obtain ⟨B,bound⟩:=((isCompact_closedBall r₀ (ε/2)).prod (isCompact_Icc (a := -T) (b := T))).exists_bound_of_continuousOn cg.continuousOn
  let bnd:=K.indicator (fun _:ℝ=>B)
  have bi:Integrable bnd:=(integrable_indicator_iff measurableSet_Icc).mpr ((continuous_const :Continuous (fun _:ℝ=>B)).continuousOn.integrableOn_compact isCompact_Icc)
  have paid:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (F := f) (F' := g) (bound := bnd) n
    (Eventually.of_forall (fun r=>(cf r).aestronglyMeasurable)) fin atD.aestronglyMeasurable
    (Eventually.of_forall (fun s (x:ℝ) (inN:x∈N)=>by
      by_cases sIn:s∈K
      · rw [show bnd s=B from indicator_of_mem sIn _];exact bound (x,s) ⟨ball_subset_closedBall inN,sIn⟩
      · rw [usable x inN s sIn,show bnd s=0 from indicator_of_notMem sIn _,norm_zero])) bi
    (Eventually.of_forall (fun s (r:ℝ) (_:r∈N)=>idf s r))
  have plus:0<D q:=by change 0<deriv h (α q*r₀+β q)*α q;rw [cross];exact mul_pos hz (positive q)
  exact ⟨paid.1,integral_pos_of_integrable_nonneg_nonzero atD paid.1 (fun s=>mul_nonneg mon.deriv_nonneg (positive s).le) plus.ne',paid.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_regularized_sheet_time_has_its_positive_derivative_on_the_whole_attained_affine_fibre
