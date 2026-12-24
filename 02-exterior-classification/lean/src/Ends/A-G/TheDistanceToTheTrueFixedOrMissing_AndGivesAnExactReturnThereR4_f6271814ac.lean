import C30RSeatEndsANonemptyProperMissingOriginSetGivesAnExactPositiveReturnUsingOnlyTheRealTransverseStationaryFlowboxesAndTheirIntrinsicDistanceR2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology Interval NNReal
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- If an invariant compact angular surface has stationary zeroes, the
true fixed set itself can serve as the reference. Positive-distance
levels never meet the fixed set, so there is no need to construct a
fictitious transverse flowbox at a stationary zero. -/
theorem a_nontrivial_closed_stationary_region_with_flowboxes_only_on_its_complement_has_an_exact_positive_time_return_at_a_point_strictly_outside_that_region
    {C:Type*}[MetricSpace C][ConnectedSpace C][CompactSpace C]
    (P:ℝ→C→C)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (iso:∀s,Isometry (P s))(V:Set C)(closed:IsClosed V)(some:V.Nonempty)(miss:Vᶜ.Nonempty)
    (invariant:∀s,P s '' V=V)(B:∀x:↥(Vᶜ : Set C),RealAngularFlowRectangle P x.val):
    ∃(y:C),y∉V ∧ ∃T>0,P T y=y:=by
  classical
  let d:C→ℝ:=fun x=>infDist x V
  have lip:LipschitzWith 1 d:=Metric.lipschitz_infDist_pt V
  have inv(s:ℝ)(x:C):d (P s x)=d x:=
    WedgeEdge.original_label_invariant_distance P V invariant iso s x
  have good:∃(x:↥(Vᶜ : Set C))(t:ℝ),t∈(B x).span ∧ deriv (d∘(B x).sectionCurve) t≠0:=by
    by_contra no
    have vanish (x:↥(Vᶜ : Set C))(t:ℝ)(ht:t∈(B x).span):deriv (d∘(B x).sectionCurve) t=0:=by
      by_contra hn
      exact no ⟨x,t,ht,hn⟩
    have flat (x:↥(Vᶜ : Set C))(a b:ℝ)(ha:a∈(B x).span)(hb:b∈(B x).span):
        d ((B x).sectionCurve a)=d ((B x).sectionCurve b):=by
      let f:=d∘(B x).sectionCurve
      obtain ⟨K,lk⟩:=(B x).price a ha b hb
      have fc:=lip.comp_lipschitzOnWith lk
      have ac:AbsolutelyContinuousOnInterval f a b:=fc.absolutelyContinuousOnInterval
      have v:EqOn (deriv f) (fun _:ℝ=>0) (uIcc a b):=fun z hz=>vanish x z ((B x).lineInterval a ha b hb hz)
      have money:∫ z in a..b,deriv f z=0:=(intervalIntegral.integral_congr v).trans (by simp)
      have val:f b-f a=0:=ac.integral_deriv_eq_sub.symm.trans money
      exact (sub_eq_zero.mp val).symm
    have room(x:↥(Vᶜ : Set C))(w:C)(hw:w∈(B x).box.target):d w=d x.val:=by
      let e:=(B x).box
      let γ:=(B x).sectionCurve
      have ev (v:C)(hv:v∈e.target):d v=d (γ (e.symm v).2):=by
        calc
          d v=d (e (e.symm v)):=congrArg d (e.right_inv hv).symm
          _=d (P (e.symm v).1 (γ (e.symm v).2)):=congrArg d ((B x).writes _ (e.map_target hv))
          _=d (γ (e.symm v).2):=inv _ _
      have hx:= (B x).atPoint
      exact (ev w hw).trans ((flat x _ _ ((B x).transverse _ (e.map_target hw))
       ((B x).transverse _ (e.map_target hx))).trans (ev x.val hx).symm)
    obtain ⟨q,hq⟩:=miss
    have positive:0<d q:=(closed.notMem_iff_infDist_pos some).mp hq
    let Z:Set C:={y|d y=d q}
    have zc:IsClosed Z:=isClosed_eq lip.continuous continuous_const
    have zo:IsOpen Z:=isOpen_iff_mem_nhds.mpr (by
      intro y hy
      have nv:y∉V:=by
        intro inside
        have yz:d y=0:=infDist_zero_of_mem inside
        exact positive.ne' (hy.symm.trans yz)
      let v:↥(Vᶜ : Set C):=⟨y,nv⟩
      exact Filter.mem_of_superset ((B v).box.open_target.mem_nhds (B v).atPoint)
        (fun w hw=>(room v w hw).trans hy))
    have zu:Z=univ:=IsClopen.eq_univ ⟨zc,zo⟩ ⟨q,rfl⟩
    obtain ⟨p,hp⟩:=some
    have eq:d p=d q:=show p∈Z from zu ▸ mem_univ p
    exact positive.ne' (eq.symm.trans (infDist_zero_of_mem hp))
  obtain ⟨x,t,ht,der⟩:=good
  let e:=(B x).box
  let γ:=(B x).sectionCurve
  let f:=d∘γ
  have start:((0:ℝ),t)∈e.source:=(B x).zeroLine t ht
  have e0:e (0,t)=γ t:=((B x).writes _ start).trans (zero _)
  have tgt:γ t∈e.target:=e0 ▸ e.map_source start
  have recon:e.symm (γ t)=(0,t):=e0 ▸ e.left_inv start
  have inT:e.target∈𝓝 (γ t):=e.open_target.mem_nhds tgt
  have ct:ContinuousAt e.symm (γ t):=(e.symm.continuousOn _ tgt).continuousAt inT
  have s0:Tendsto (fun v:C=>(e.symm v).1) (𝓝 (γ t)) (𝓝 (0:ℝ)):=
    by
      have h : Tendsto (fun v:C=>(e.symm v).1) (𝓝 (γ t)) (𝓝 (e.symm (γ t)).1) := (continuous_fst.continuousAt.comp ct).tendsto
      simpa only [recon] using h
  have l0:Tendsto (fun v:C=>(e.symm v).2) (𝓝 (γ t)) (𝓝 t):=
    by
      have h : Tendsto (fun v:C=>(e.symm v).2) (𝓝 (γ t)) (𝓝 (e.symm (γ t)).2) := (continuous_snd.continuousAt.comp ct).tendsto
      simpa only [recon] using h
  have isolated:∀ᶠ z in 𝓝 t,f z=f t→z=t:=by
    have lim: Tendsto (slope f t) (𝓝[≠] t) (𝓝 (deriv f t)):=
      (differentiableAt_of_deriv_ne_zero der).hasDerivAt.tendsto_slope
    have away:∀ᶠ z in 𝓝[≠] t,slope f t z≠0:=lim.eventually (isOpen_ne.mem_nhds der)
    filter_upwards [eventually_nhdsWithin_iff.mp away] with z hz
    intro eq
    by_contra ne
    exact (hz ne) (by simp [slope_def_field,eq])
  have hits:=l0.eventually isolated
  have near:=s0.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
  have off:γ t∉V:=by
    intro inside
    have mn:IsLocalMin f t:=Filter.Eventually.of_forall (fun z=>by
      change infDist (γ t) V ≤ infDist (γ z) V
      rw [infDist_zero_of_mem inside]
      exact infDist_nonneg)
    exact der mn.deriv_eq_zero
  refine ⟨γ t,off,WedgeEdge.original_label_return_distance_coordinate_fixes_exactly P group iso (γ t) 1 ?_⟩
  filter_upwards [inT,hits,near] with w hw hit time
  intro a arrive
  let u:=e.symm w
  have up:u∈e.source:=e.map_target hw
  have eq:w=P u.1 (γ u.2):=(e.right_inv hw).symm.trans ((B x).writes _ up)
  have level:f u.2=f t:= (inv u.1 (γ u.2)).symm.trans ((congrArg d eq.symm).trans ((congrArg d arrive).trans (inv a (γ t))))
  have ut:u.2=t:=hit level
  refine ⟨u.1,le_of_lt (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using time),?_⟩
  simpa only [ut] using eq.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_nontrivial_closed_stationary_region_with_flowboxes_only_on_its_complement_has_an_exact_positive_time_return_at_a_point_strictly_outside_that_region
