import TOD2_CORNER_LABEL_ACTUAL_FLOWBOX_DISTANCE_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Connected.Clopen
open Set Filter Function Metric Topology MeasureTheory
open scoped Topology Interval NNReal
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- A usual actual two-dimensional local flow rectangle, retaining the original
flow and a single transverse parameter. Only the length-Lipschitz estimate on
compact subsegments of this real transverse line is used. -/
structure RealAngularFlowRectangle {C:Type*}[MetricSpace C](P:ℝ→C→C)(x:C) where
  box:OpenPartialHomeomorph (ℝ×ℝ) C
  sectionCurve:ℝ→C
  span:Set ℝ
  atPoint:x∈box.target
  zeroLine:∀t∈span,((0:ℝ),t)∈box.source
  transverse:∀w∈box.source,w.2∈span
  lineInterval:∀i∈span,∀j∈span,uIcc i j⊆span
  writes:∀w∈box.source,box w=P w.1 (sectionCurve w.2)
  price:∀i∈span,∀j∈span,∃K:ℝ≥0,LipschitzOnWith K sectionCurve (uIcc i j)

private theorem genuine_level_is_isolated_at_a_nonzero_transverse_reading
    (f:ℝ→ℝ)(x:ℝ)(df:deriv f x≠0):∀ᶠ z in 𝓝 x,f z=f x→z=x:=by
  have lim: Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)):=
    (differentiableAt_of_deriv_ne_zero df).hasDerivAt.tendsto_slope
  have away:∀ᶠ y in 𝓝[≠] x,slope f x y≠0:=
    lim.eventually (isOpen_ne.mem_nhds df)
  have punct:=eventually_nhdsWithin_iff.mp away
  filter_upwards [punct] with y hy
  intro eq
  by_contra ny
  exact (hy ny) (by simp [slope_def_field,eq])

/-- A compact connected two-dimensional physical label component with a
nontrivial invariant missing-origin region has a real *exact* positive return
when the stationary vector has no zero. No minimizing geodesic is needed.
The observable is the original metric distance to V; only one derivative
on one real cross-section is used. -/
theorem an_actual_nontrivial_missing_origin_set_has_an_exact_return_with_a_transverse_nonzero_distance_reading
    {C:Type*}[MetricSpace C][ConnectedSpace C][CompactSpace C]
    (P:ℝ→C→C)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (iso:∀s,Isometry (P s))(V:Set C)(closed:IsClosed V)(some:V.Nonempty)(miss:Vᶜ.Nonempty)
    (invariant:∀s,P s '' V=V)(B:∀x:C,RealAngularFlowRectangle P x):
    ∃ (x:C)(t:ℝ),t∈(B x).span ∧
      deriv (fun z:ℝ=>infDist ((B x).sectionCurve z) V) t≠0 ∧
      ∃T>0,P T ((B x).sectionCurve t)=(B x).sectionCurve t:=by
  classical
  let d:C→ℝ:=fun x=>infDist x V
  have lip:LipschitzWith 1 d:=Metric.lipschitz_infDist_pt V
  have inv(s:ℝ)(x:C):d (P s x)=d x:=
    WedgeEdge.original_label_invariant_distance P V invariant iso s x
  have good:∃(x:C)(t:ℝ),t∈(B x).span ∧ deriv (d∘(B x).sectionCurve) t≠0:=by
    by_contra no
    have vanish (x:C)(t:ℝ)(ht:t∈(B x).span):deriv (d∘(B x).sectionCurve) t=0:=by
      by_contra hn
      exact no ⟨x,t,ht,hn⟩
    have flat (x:C)(a b:ℝ)(ha:a∈(B x).span)(hb:b∈(B x).span):
        d ((B x).sectionCurve a)=d ((B x).sectionCurve b):=by
      let f:=d∘(B x).sectionCurve
      obtain ⟨K,lk⟩:=(B x).price a ha b hb
      have fc:=lip.comp_lipschitzOnWith lk
      have ac:AbsolutelyContinuousOnInterval f a b:=fc.absolutelyContinuousOnInterval
      have v:EqOn (deriv f) (fun _:ℝ=>0) (uIcc a b):=fun z hz=>vanish x z ((B x).lineInterval a ha b hb hz)
      have money:∫ z in a..b,deriv f z=0:=(intervalIntegral.integral_congr v).trans (by simp)
      have val:f b-f a=0:=ac.integral_deriv_eq_sub.symm.trans money
      exact (sub_eq_zero.mp val).symm
    have room(x:C)(w:C)(hw:w∈(B x).box.target):d w=d x:=by
      let e:=(B x).box
      let γ:=(B x).sectionCurve
      have ev (v:C)(hv:v∈e.target):d v=d (γ (e.symm v).2):=by
        calc
          d v=d (e (e.symm v)):=congrArg d (e.right_inv hv).symm
          _=d (P (e.symm v).1 (γ (e.symm v).2)):=congrArg d ((B x).writes _ (e.map_target hv))
          _=d (γ (e.symm v).2):=inv _ _
      have hx:= (B x).atPoint
      exact (ev w hw).trans ((flat x _ _ ((B x).transverse _ (e.map_target hw))
       ((B x).transverse _ (e.map_target hx))).trans (ev x hx).symm)
    let Z:Set C:={y|d y=0}
    have zc:IsClosed Z:=isClosed_eq lip.continuous continuous_const
    have zo:IsOpen Z:=isOpen_iff_mem_nhds.mpr (by
      intro x hx
      exact Filter.mem_of_superset ((B x).box.open_target.mem_nhds (B x).atPoint)
        (fun w hw=>(room x w hw).trans hx))
    obtain ⟨p,hp⟩:=some
    have zu:Z=univ:=IsClopen.eq_univ ⟨zc,zo⟩ ⟨p,infDist_zero_of_mem hp⟩
    obtain ⟨q,hq⟩:=miss
    have zq:q∈Z:=zu ▸ mem_univ q
    exact ((closed.notMem_iff_infDist_pos ⟨p,hp⟩).mp hq).ne' zq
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
  have s0:Tendsto (fun v:C=>(e.symm v).1) (𝓝 (γ t)) (𝓝 (0:ℝ)):=by
    have h₁ : Tendsto (fun v:C=>(e.symm v).1) (𝓝 (γ t)) (𝓝 (e.symm (γ t)).1) := (continuous_fst.continuousAt.comp ct).tendsto
    simpa only [recon] using h₁
  have l0:Tendsto (fun v:C=>(e.symm v).2) (𝓝 (γ t)) (𝓝 t):=by
    have h₁ : Tendsto (fun v:C=>(e.symm v).2) (𝓝 (γ t)) (𝓝 (e.symm (γ t)).2) := (continuous_snd.continuousAt.comp ct).tendsto
    simpa only [recon] using h₁
  have hits:=l0.eventually (genuine_level_is_isolated_at_a_nonzero_transverse_reading f t der)
  have near:=s0.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
  refine ⟨x,t,ht,der,WedgeEdge.original_label_return_distance_coordinate_fixes_exactly P group iso (γ t) 1 ?_⟩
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
#print axioms EMClassification.C30RSeatEnds.an_actual_nontrivial_missing_origin_set_has_an_exact_return_with_a_transverse_nonzero_distance_reading
