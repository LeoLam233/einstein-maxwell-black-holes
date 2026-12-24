import C30RSeatEndsLocalPhysicalCollarCut
import integration_tod3.RestActualNativeSectionAmbientFrame
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem the_same_smooth_scalar_at_a_true_event_pairs_with_its_original_observer_as_the_chart_derivative_of_the_same_scalar
    (H:ClassificationInput (M:=M) (S:=S))(d:M→ℝ)(a p:M)
    (hp:p∈(extChartAt STModel a).source)(dq:MDifferentiableAt STModel RModel d p):
    let e:=extChartAt STModel a
    fderiv ℝ (d∘e.symm) (e p) (writtenTime H.timeDirection a (e p))=mfderiv STModel RModel d p (H.timeDirection p):=by
  intro e
  have ue:e p∈e.target:=e.map_source hp
  have de:MDifferentiableAt STModel RModel d (e.symm (e p)):=(e.left_inv hp).symm ▸ dq
  have er:MDifferentiableAt NativeSpaceTimeModel STModel e.symm (e p):=
    ((contMDiffOn_extChartAt_symm (n:=∞) a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds ue)).mdifferentiableAt (by simp)
  have diff:=mfderiv_comp (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=RModel) (e p) de er
  have price:=congrArg (fun L:TangentSpace NativeSpaceTimeModel (e p)→L[ℝ]TangentSpace RModel ((d∘e.symm) (e p))=>
    L (show TangentSpace NativeSpaceTimeModel (e p) from writtenTime H.timeDirection a (e p))) diff
  calc
    _ = mfderiv NativeSpaceTimeModel RModel (d∘e.symm) (e p) (writtenTime H.timeDirection a (e p)) :=by
      exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (writtenTime H.timeDirection a (e p))) (mfderiv_eq_fderiv (f:=d∘e.symm) (x:=e p)).symm
    _ = mfderiv STModel RModel d (e.symm (e p)) (mfderiv NativeSpaceTimeModel STModel e.symm (e p) (writtenTime H.timeDirection a (e p))) :=price
    _ = mfderiv STModel RModel d (e.symm (e p)) (H.timeDirection (e.symm (e p))) := congrArg
      (fun v:TVec (e.symm (e p))=>mfderiv STModel RModel d (e.symm (e p)) v) (writtenTime_read H.timeDirection a (e p) ue)
    _ = _ :=by rw [e.left_inv hp]

/-- The observer is only continuous. Its sign against an original smooth
covector is nevertheless open at the *original spacetime event*. -/
theorem the_positive_future_observer_price_of_a_true_smooth_scalar_on_spacetime_persists_at_all_nearby_original_events
    (H:ClassificationInput (M:=M) (S:=S))(d:M→ℝ)(p:M)(dc:ContMDiffAt STModel RModel ∞ d p)
    (pos:(0:ℝ)<(mfderiv STModel RModel d p (H.timeDirection p) : ℝ)):
    ∀ᶠ q in 𝓝 p,MDifferentiableAt STModel RModel d q ∧
      (0:ℝ)<(mfderiv STModel RModel d q (H.timeDirection q) : ℝ):=by
  let e:=extChartAt STModel p
  let b:=e p
  have ep:p∈e.source:=mem_extChartAt_source _
  have eb:b∈e.target:=e.map_source ep
  have ec:ContMDiffAt STModel NativeSpaceTimeModel ∞ e p:=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have ei:ContMDiffAt NativeSpaceTimeModel STModel ∞ e.symm b:=
    (contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds eb)
  have dp:ContMDiffAt STModel RModel ∞ d (e.symm b):=by rw [show e.symm b=p from e.left_inv ep];exact dc
  let f:=d∘e.symm
  have fc:ContDiffAt ℝ ∞ f b:=contMDiffAt_iff_contDiffAt.mp (dp.comp b ei)
  let g:=fun u:SpaceTimeModel=>fderiv ℝ f u (writtenTime H.timeDirection p u)
  have gc:ContinuousAt g b:=(fc.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply
    (((H.direction_continuous p) b eb).continuousAt ((isOpen_extChartAt_target p).mem_nhds eb))
  have near:∀ᶠ q in 𝓝 p,MDifferentiableAt STModel RModel d q:=
    ((contMDiffAt_iff_contMDiffAt_nhds (n:=1) (by simp)).mp (dc.of_le (by simp))).mono (fun _ v=>v.mdifferentiableAt one_ne_zero)
  have coord(q:M)(hq:q∈e.source)(dq:MDifferentiableAt STModel RModel d q):
      g (e q)=mfderiv STModel RModel d q (H.timeDirection q):=by
    exact the_same_smooth_scalar_at_a_true_event_pairs_with_its_original_observer_as_the_chart_derivative_of_the_same_scalar H d p q hq dq
  have atb:0<g b:=by rw [show g b=mfderiv STModel RModel d p (H.timeDirection p) from coord p ep (dc.mdifferentiableAt (by simp))];exact pos
  have ok:∀ᶠ q in 𝓝 p,0<g (e q):=ec.continuousAt.tendsto.eventually (gc.tendsto.eventually (Ioi_mem_nhds atb))
  filter_upwards [ok,near,(isOpen_extChartAt_source p).mem_nhds ep] with q gq dq hq
  exact ⟨dq,(coord q hq dq) ▸ gq⟩

/-- At a finite material label use its own actual finite-face function.
A nonzero future (or past, with the same reversal ζ) null flight at the
edge suffices. This returns a *single* scalar on a whole true old room,
strict signs both on the future observer and on the material time
column, and the correct zero germ on the labelled side. In particular
the material column need not stay causal off the original horizon. -/
theorem every_finite_old_section_label_with_a_genuine_oriented_material_time_column_has_one_entire_original_room_where_its_true_section_conormal_has_both_actual_signs
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet){E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (J:E→M)(x v:E)(ζ:ℝ)(jp:J x=l.val.point)(js:ContMDiffAt 𝓘(ℝ,E) STModel ∞ J x)
    (future:FutureCausal H.g H.timeDirection (J x) (ζ • (mfderiv 𝓘(ℝ,E) STModel J x v))):
    ∃(t:ℝ)(y:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.point t y)(V U:Set M),
       IsOpen V ∧ V⊆H.outside ∧ l.val.germ=𝓝[V] l.val.point ∧ IsOpen U ∧ l.val.point∈U ∧
       (∀u:H.outside,u.val∈U∩V→(u∈R.sectionSet↔A.rho u.val=0)) ∧
       ∀ᶠ z in 𝓝 x, J z∈U ∧ MDifferentiableAt STModel RModel A.rho (J z) ∧
         (0:ℝ)<(mfderiv STModel RModel A.rho (J z) (H.timeDirection (J z)) : ℝ) ∧
         0<ζ*(fderiv ℝ (A.rho ∘ J) z v):=by
  obtain ⟨_,_,_,faces⟩:=R.mixed
  obtain ⟨t,y,A,V,U,vo,vs,germ,uo,center,_,read,_⟩:=faces l
  have dc:ContMDiffAt STModel RModel ∞ A.rho (J x):=jp.symm ▸ A.rho_smooth
  have pos:(0:ℝ)<(mfderiv STModel RModel A.rho (J x) (ζ • (mfderiv 𝓘(ℝ,E) STModel J x v)) : ℝ):=by
    let w:=ζ • mfderiv 𝓘(ℝ,E) STModel J x v
    have f:∀u:TVec (J x),FutureCausal H.g H.timeDirection (J x) u →
      (0:ℝ)<(mfderiv STModel RModel A.rho (J x) u : ℝ):=jp.symm ▸ A.future_sign
    exact f w future
  have observer:(0:ℝ)<(mfderiv STModel RModel A.rho (J x) (H.timeDirection (J x)) : ℝ):=by
    have h:=H.timelike_direction (J x)
    have f:∀u:TVec (J x),FutureCausal H.g H.timeDirection (J x) u →
      (0:ℝ)<(mfderiv STModel RModel A.rho (J x) u : ℝ):=jp.symm ▸ A.future_sign
    exact f _ ⟨h.le,h⟩
  have val:0<ζ*(fderiv ℝ (A.rho∘J) x v):=by
    have diff:=mfderiv_comp (I:=𝓘(ℝ,E)) (I':=STModel) (I'':=RModel) x (dc.mdifferentiableAt (by simp)) (js.mdifferentiableAt (by simp))
    have line:=congrArg (fun L:TangentSpace 𝓘(ℝ,E) x→L[ℝ]TangentSpace RModel ((A.rho∘J) x)=>
      L (show TangentSpace 𝓘(ℝ,E) x from ζ • v)) diff
    have eq:(fderiv ℝ (A.rho∘J) x (ζ • v):ℝ)=(mfderiv STModel RModel A.rho (J x) (ζ • mfderiv 𝓘(ℝ,E) STModel J x v):ℝ):=by
      calc
        _ = mfderiv 𝓘(ℝ,E) RModel (A.rho∘J) x (ζ • v) :=by
          exact congrArg (fun L:E→L[ℝ]ℝ=>L (ζ • v)) (mfderiv_eq_fderiv (f:=A.rho∘J) (x:=x)).symm
        _ = mfderiv STModel RModel A.rho (J x) (mfderiv 𝓘(ℝ,E) STModel J x (ζ • v)) :=line
        _ = _ := congrArg (fun w:TVec (J x)=>mfderiv STModel RModel A.rho (J x) w) ((mfderiv 𝓘(ℝ,E) STModel J x).map_smul ζ v)
    rw [←eq,map_smul,smul_eq_mul] at pos
    exact pos
  have fC:ContDiffAt ℝ ∞ (A.rho∘J) x:=contMDiffAt_iff_contDiffAt.mp (dc.comp x js)
  have dC:ContinuousAt (fun z:E=>ζ*(fderiv ℝ (A.rho∘J) z v)) x:=continuousAt_const.mul
    ((fC.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const)
  have ok:∀ᶠ z in 𝓝 x,0<ζ*(fderiv ℝ (A.rho∘J) z v):=dC.tendsto.eventually (Ioi_mem_nhds val)
  have os:=js.continuousAt.tendsto.eventually
    (the_positive_future_observer_price_of_a_true_smooth_scalar_on_spacetime_persists_at_all_nearby_original_events H A.rho (J x) dc observer)
  have inU:∀ᶠ z in 𝓝 x,J z∈U:=js.continuousAt.tendsto.eventually (uo.mem_nhds (jp.symm ▸ center))
  exact ⟨t,y,A,V,U,vo,vs,germ,uo,center,read,by filter_upwards [inU,os,ok] with z uz oz kz; exact ⟨uz,oz.1,oz.2,kz⟩⟩

/-- The same scalar can be read at the old graph using *any* genuine
ambient chart. Its zero on the old graph pays the three vanishing
spatial rows, not a guessed tangent plane. -/
theorem a_single_true_spacetime_defining_scalar_with_its_physical_material_and_observer_signs_gives_all_three_old_graph_conormal_rows_in_the_actual_signed_degree_anchor
    (H:ClassificationInput (M:=M) (S:=S))(d:M→ℝ)(p a:M)(ha:p∈(extChartAt STModel a).source)
    (dc:MDifferentiableAt STModel RModel d p)
    (J:SpaceTimeModel→M)(z:SpaceTimeModel)(jf:J z=p)(js:ContMDiffAt NativeSpaceTimeModel STModel ∞ J z)
    (g:SpaceModel→M)(x:SpaceModel)(gf:g x=p)(gs:ContMDiffAt NativeSpaceModel STModel ∞ g x)
    (ζ:ℝ)(price:0<ζ*fderiv ℝ (d∘J) z (eAxis 0))
    (obs:(0:ℝ)<(mfderiv STModel RModel d p (H.timeDirection p) : ℝ))
    (level:(d∘g)=ᶠ[𝓝 x] fun _:SpaceModel=>(0:ℝ)):
    let e:=extChartAt STModel a;let ℓ:=fderiv ℝ (d∘e.symm) (e p)
    0<ℓ (writtenTime H.timeDirection a (e p)) ∧
      0<ζ*ℓ (fderiv ℝ (e∘J) z (eAxis 0)) ∧
      ∀v,ℓ (fderiv ℝ (e∘g) x v)=0:=by
  intro e ℓ
  have ei:MDifferentiableAt NativeSpaceTimeModel STModel e.symm (e p):=
    ((contMDiffOn_extChartAt_symm (n:=∞) a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds (e.map_source ha))).mdifferentiableAt (by simp)
  have ec:ContMDiffAt STModel NativeSpaceTimeModel ∞ e p:=contMDiffAt_extChartAt'
    (by simpa only [e,extChartAt_source] using ha)
  have de:MDifferentiableAt STModel RModel d (e.symm (e p)):=(e.left_inv ha).symm ▸ dc
  have ld:DifferentiableAt ℝ (d∘e.symm) (e p):=mdifferentiableAt_iff_differentiableAt.mp (de.comp (e p) ei)
  have v0:ℓ (writtenTime H.timeDirection a (e p))=mfderiv STModel RModel d p (H.timeDirection p):=by
    exact the_same_smooth_scalar_at_a_true_event_pairs_with_its_original_observer_as_the_chart_derivative_of_the_same_scalar H d a p ha dc
  have read {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
      (v:X→M)(w:X)(event:v w=p)(vs:ContMDiffAt 𝓘(ℝ,X) STModel ∞ v w):
      ℓ.comp (fderiv ℝ (e∘v) w)=fderiv ℝ (d∘v) w:=by
    have es:ContMDiffAt STModel NativeSpaceTimeModel ∞ e (v w):=event.symm ▸ ec
    have cv:DifferentiableAt ℝ (e∘v) w:=(contMDiffAt_iff_contDiffAt.mp (es.comp w vs)).differentiableAt (by simp)
    have dr:HasFDerivAt (d∘e.symm) ℓ ((e∘v) w):=by
      change HasFDerivAt (d∘e.symm) ℓ (e (v w));rw [event];exact ld.hasFDerivAt
    have germ:(d∘v)=ᶠ[𝓝 w] (d∘e.symm)∘(e∘v):=by
      filter_upwards [vs.continuousAt.tendsto.eventually ((isOpen_extChartAt_source a).mem_nhds (event.symm ▸ ha))] with u hu
      exact congrArg d (e.left_inv hu).symm
    exact (dr.comp w cv.hasFDerivAt).fderiv.symm.trans germ.fderiv_eq.symm
  refine ⟨v0.symm ▸ obs,?_,?_⟩
  · have eq:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis 0)) (read J z jf js)
    exact (congrArg (fun t:ℝ=>ζ*t) eq).symm ▸ price
  · intro v
    have eq:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L v) (read g x gf gs)
    change ℓ (fderiv ℝ (e∘g) x v)=fderiv ℝ (d∘g) x v at eq
    rw [eq,level.fderiv_eq]
    have hz : fderiv ℝ (fun _ : SpaceModel => (0:ℝ)) x = 0 :=
      (hasFDerivAt_const (c:=(0:ℝ)) (x:=x)).fderiv
    rw [hz]; rfl

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_finite_old_section_label_with_a_genuine_oriented_material_time_column_has_one_entire_original_room_where_its_true_section_conormal_has_both_actual_signs
