import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Smoothness in *both directions* of an already identified local branch
of the actual stationary quotient follows from the native four-dimensional
material room, not from a topological local inverse.  The same original
product supplies the section through the chosen representative.  After
inverting the spacetime chart along it, subtract the actual recovered
time by the moving angular action. This gives the entire inverse, including
its radial and angular slots; neither the orbit time nor the angular
origin is chosen again at a nearby point. -/
theorem the_true_original_end_reference_is_smoothly_inverted_in_the_stationary_quotient_by_its_physical_local_inverse_clock
    (H:ClassificationInput (M:=M) (S:=S))
    {E N B:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace N]
    (I:ModelWithCorners ℝ E N)[TopologicalSpace B][ChartedSpace N B][IsManifold I ∞ B]
    (P:StationaryFlow B)(ξ:ℝ)
    (J:ℝ×B→H.actualOutsideOpen)
    (K:H.actualOutsideOpen→ℝ×B)
    (b:OpenPartialHomeomorph B (OrbitSpace H.flow H.outside))(y:B):
    letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let z:ℝ×B:=(0,y);let p:=J z;let q:=b y;let π:=H.actualOrbitProjection
    y∈b.source → ContMDiffAt (RModel.prod I) STModel ∞ J z → K p=z →
    ContMDiffAt STModel (RModel.prod I) ∞ K p → (∀ᶠ m in 𝓝 p,J (K m)=m) →
    ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×B=>P.eval w.1 w.2) →
    b=ᶠ[𝓝 y](fun w:B=>π (J (0,w))) →
    (∀ᶠ w:ℝ×B in 𝓝 z,H.flow.eval (ξ*w.1) (J (0,P.eval (-w.1) w.2)).val=(J w).val) →
    ContMDiffAt I CutModel ∞ b y ∧ ContMDiffAt CutModel I ∞ b.symm q ∧
    ∃s:OrbitSpace H.flow H.outside→H.actualOutsideOpen,ContMDiff CutModel STModel ∞ s ∧
      s q=p ∧ (∀q',π (s q')=q') ∧
      b.symm=ᶠ[𝓝 q](fun q'=>let k:=K (s q');P.eval (-k.1) k.2):=by
  letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI :IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro z p q π by₀ jp Kp inverse rightInv motion zero equiv
  have fixed:q=π p:=zero.eq_of_nhds
  have insert:ContMDiffAt I (RModel.prod I) ∞ (fun w:B=>((0:ℝ),w)) y:=
    contMDiffAt_const.prodMk contMDiffAt_id
  have forw:ContMDiffAt I CutModel ∞ b y:=
    ((H.actualOrbitProjection_smooth.contMDiffAt).comp y (jp.comp y insert)).congr_of_eventuallyEq zero
  obtain ⟨t,_,a,_,ai,coordinates,_⟩:=H.actualSmoothAffineProduct
  let s:=fun q':OrbitSpace H.flow H.outside=>a.symm (t p,q')
  have ss:ContMDiff CutModel STModel ∞ s:=ai.comp (contMDiff_const.prodMk contMDiff_id)
  have ap:a p=(t p,q):=(coordinates p).trans (congrArg (Prod.mk (t p)) fixed.symm)
  have sp:s q=p:=by change a.symm (t p,q)=p;rw [←ap,a.symm_apply_apply]
  have sq(q':OrbitSpace H.flow H.outside):π (s q')=q':=by
    have eq: (t (s q'),π (s q'))=(t p,q') :=(coordinates (s q')).symm.trans (a.apply_symm_apply _)
    exact congrArg Prod.snd eq
  let k:=fun q':OrbitSpace H.flow H.outside=>K (s q')
  have kz:k q=z:=by change K (s q)=z;rw [sp,Kp]
  have mk:ContMDiffAt CutModel (RModel.prod I) ∞ k q:=
    (show ContMDiffAt STModel (RModel.prod I) ∞ K (s q) from sp.symm ▸ inverse).comp q ss.contMDiffAt
  have near:Tendsto k (𝓝 q) (𝓝 z):=kz ▸ mk.continuousAt.tendsto
  let A:=fun w:ℝ×B=>P.eval (-w.1) w.2
  have neg:ContMDiff RModel RModel ∞ (fun t:ℝ=>-t):=contMDiff_iff_contDiff.mpr contDiff_id.neg
  have ma:ContMDiff (RModel.prod I) I ∞ A:=motion.comp ((neg.comp contMDiff_fst).prodMk contMDiff_snd)
  let v:=A∘k
  have mv:ContMDiffAt CutModel I ∞ v q:=ma.contMDiffAt.comp q mk
  have vy:v q=y:=by
    change P.eval (-(k q).1) (k q).2=y
    rw [kz];change P.eval (-(0:ℝ)) y=y;rw [neg_zero,P.zero]
  have nv:Tendsto v (𝓝 q) (𝓝 y):=vy ▸ mv.continuousAt.tendsto
  have read:b.symm=ᶠ[𝓝 q] v:=by
    have through:Tendsto s (𝓝 q) (𝓝 p):=sp ▸ ss.continuous.continuousAt.tendsto
    filter_upwards [near.eventually equiv,nv.eventually zero,
      nv.eventually (b.open_source.mem_nhds by₀),through.eventually rightInv] with w law localB src jval
    have orbit:π (J (0,v w))=π (J (k w)):=Quotient.sound ⟨ξ*(k w).1,law⟩
    have same:b (v w)=w:=localB.trans (orbit.trans ((congrArg π jval).trans (sq w)))
    exact (congrArg b.symm same.symm).trans (b.left_inv src)
  exact ⟨forw,mv.congr_of_eventuallyEq read,s,ss,sp,sq,read⟩
/-- The ordinary or mixed positive material chart is written (r,(t,y)) in
the actual spacetime, whereas the old stationary product uses (t,(r,y)).
Starting with the former local smooth inverse (as supplied in the pure case
by the compact normal exponential), this theorem pays both directions in
the physical quotient itself.  Its radial output is literally the
first coordinate of the original spacetime inverse at one fixed old time. -/
theorem the_genuine_four_dimensional_positive_material_exponential_room_of_an_original_end_gives_both_smooth_directions_of_its_true_radial_and_angular_quotient_chart_and_the_literal_physical_inverse_radius
    (H:ClassificationInput (M:=M) (S:=S))
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (P:StationaryFlow C)(ξ:ℝ)(J:ℝ×(ℝ×C)→M)
    (U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M)
    (b:OpenPartialHomeomorph (ℝ×C) (OrbitSpace H.flow H.outside))(r:ℝ)(y:C):
    letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let I:=𝓘(ℝ,ℝ×ℝ);let I3:=RModel.prod I;let I4:=RModel.prod I3
    let z:ℝ×(ℝ×C):=(r,(0,y));let q:=b (r,y)
    (r,y)∈b.source → z∈U.source → EqOn J U U.source →
    ContMDiffAt I4 STModel ∞ J z → ContMDiffAt STModel I4 ∞ U.symm (J z) →
    ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P.eval w.1 w.2) →
    (∀ᶠ v:ℝ×C in 𝓝 (r,y),∃h:J (v.1,(0,v.2))∈H.outside,
       b v=H.actualOrbitProjection ⟨J (v.1,(0,v.2)),h⟩) →
    (∀ᶠ v:ℝ×(ℝ×C) in 𝓝 z,H.flow.eval (ξ*v.2.1) (J (v.1,(0,P.eval (-v.2.1) v.2.2)))=J v) →
    ContMDiffAt I3 CutModel ∞ b (r,y) ∧ ContMDiffAt CutModel I3 ∞ b.symm q ∧
    ∃s:OrbitSpace H.flow H.outside→H.actualOutsideOpen,ContMDiff CutModel STModel ∞ s ∧
      (s q).val=J z ∧ (∀q',H.actualOrbitProjection (s q')=q') ∧
      (∀ᶠ q' in 𝓝 q,let w:=U.symm (s q').val; b.symm q'=(w.1,P.eval (-w.2.1) w.2.2)):=by
  classical
  letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI :IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro I I3 I4 z q by₀ uz written js inv motion ref law
  let z':ℝ×(ℝ×C):=(0,(r,y))
  let sw:=fun w:ℝ×(ℝ×C)=>(w.2.1,(w.1,w.2.2))
  have sws:ContMDiff I4 I4 ∞ sw:=by
    have s₁:ContMDiff I4 RModel ∞ (fun w:ℝ×(ℝ×C)=>w.1):=contMDiff_fst
    have s₂:ContMDiff I4 I3 ∞ (fun w:ℝ×(ℝ×C)=>w.2):=contMDiff_snd
    exact (contMDiff_fst.comp s₂).prodMk (s₁.prodMk (contMDiff_snd.comp s₂))
  have swap (w:ℝ×(ℝ×C)):sw (sw w)=w:=rfl
  let p:H.actualOutsideOpen:=⟨J z,ref.self_of_nhds.choose⟩
  let j:=fun w:ℝ×(ℝ×C)=>if m:J (sw w)∈H.actualOutsideOpen then (⟨J (sw w),m⟩:H.actualOutsideOpen) else p
  have loc:∀ᶠ w in 𝓝 z',(j w).val=J (sw w):=by
    have inc:J (sw z')∈H.actualOutsideOpen:=p.property
    have s:ContinuousAt (J∘sw) z':=(js.comp z' sws.contMDiffAt).continuousAt
    filter_upwards [s.preimage_mem_nhds (H.actualOutsideOpen.isOpen.mem_nhds inc)] with w hw
    change (if m:J (sw w)∈H.actualOutsideOpen then (⟨J (sw w),m⟩:H.actualOutsideOpen) else p).val=_
    change J (sw w)∈H.actualOutsideOpen at hw
    simp only [dif_pos hw]
  have j0:j z'=p:=by
    have owns:J (sw z')∈H.actualOutsideOpen:=p.property
    apply Subtype.ext
    change (if m:J (sw z')∈H.actualOutsideOpen then (⟨J (sw z'),m⟩:H.actualOutsideOpen) else p).val=p.val
    rw [dif_pos owns]
  have smoothj:ContMDiffAt I4 STModel ∞ j z':=by
    apply (ContMDiffAt.subtypeVal_comp_iff H.actualOutsideOpen j z').mp
    exact (js.comp z' sws.contMDiffAt).congr_of_eventuallyEq loc
  let k:=fun m:H.actualOutsideOpen=>sw (U.symm m.val)
  have uk:U z=p.val:=(written uz).symm
  have up:p.val∈U.target:=uk ▸ U.map_source uz
  have pk:k (j z')=z':=by
    rw [j0];change sw (U.symm p.val)=z';rw [←uk,U.left_inv uz]
  have ki:ContMDiffAt STModel I4 ∞ k (j z'):=by
    rw [j0]
    exact sws.contMDiffAt.comp p (inv.comp p (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt)
  have jk:∀ᶠ m:H.actualOutsideOpen in 𝓝 (j z'),j (k m)=m:=by
    rw [j0]
    have keep:∀ᶠ m:H.actualOutsideOpen in 𝓝 p,m.val∈U.target:=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (U.open_target.mem_nhds up)
    filter_upwards [keep] with m hm
    have eq:J (sw (k m))=m.val:=(written (U.map_target hm)).trans (U.right_inv hm)
    have inside:J (sw (k m))∈H.actualOutsideOpen:=eq.symm ▸ m.property
    apply Subtype.ext
    change (if g:J (sw (k m))∈H.actualOutsideOpen then (⟨J (sw (k m)),g⟩:H.actualOutsideOpen) else p).val=m.val
    rw [dif_pos inside];exact eq
  let PA:StationaryFlow (ℝ×C):={
    eval:=fun t w=>(w.1,P.eval t w.2)
    zero:=fun w=>Prod.ext rfl (P.zero w.2)
    add:=fun s t w=>Prod.ext rfl (P.add s t w.2) }
  have pm:ContMDiff (RModel.prod I3) I3 ∞ (fun w:ℝ×(ℝ×C)=>PA.eval w.1 w.2):=by
    have time:ContMDiff I4 RModel ∞ (fun w:ℝ×(ℝ×C)=>w.1):=contMDiff_fst
    have space:ContMDiff I4 I3 ∞ (fun w:ℝ×(ℝ×C)=>w.2):=contMDiff_snd
    exact (contMDiff_fst.comp space).prodMk (motion.comp (time.prodMk (contMDiff_snd.comp space)))
  have ins:Tendsto (fun v:ℝ×C=>((0:ℝ),v)) (𝓝 (r,y)) (𝓝 z'):=
    (continuous_const.prodMk continuous_id).continuousAt
  have read:b=ᶠ[𝓝 (r,y)]fun v=>H.actualOrbitProjection (j (0,v)):=by
    filter_upwards [ref,ins.eventually loc] with v ⟨h,hv⟩ eq
    exact hv.trans (congrArg H.actualOrbitProjection (Subtype.ext eq.symm))
  let shift:=fun w:ℝ×(ℝ×C)=>((0:ℝ),PA.eval (-w.1) w.2)
  have sf:Continuous shift:=continuous_const.prodMk (pm.continuous.comp (continuous_fst.neg.prodMk continuous_snd))
  have origin:shift z'=z':=by
    change ((0:ℝ),(r,P.eval (-(0:ℝ)) y))=z';rw [neg_zero,P.zero]
  have sNear:Tendsto shift (𝓝 z') (𝓝 z'):=by
    simpa only [origin] using (sf.continuousAt : ContinuousAt shift z').tendsto
  have go:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 z',H.flow.eval (ξ*w.1) (j (0,PA.eval (-w.1) w.2)).val=(j w).val:=by
    have sn:Tendsto sw (𝓝 z') (𝓝 z):=sws.continuous.continuousAt
    filter_upwards [sn.eventually law,sNear.eventually loc,loc] with w orig source target
    change H.flow.eval (ξ*w.1) (j (shift w)).val=(j w).val
    rw [source,target];exact orig
  obtain ⟨f,g,s,ss,hp,pr,gr⟩:=
    the_true_original_end_reference_is_smoothly_inverted_in_the_stationary_quotient_by_its_physical_local_inverse_clock H I3 PA ξ j k b (r,y) by₀ smoothj pk ki jk pm read go
  exact ⟨f,g,s,ss,congrArg Subtype.val (hp.trans j0),pr,gr⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_four_dimensional_positive_material_exponential_room_of_an_original_end_gives_both_smooth_directions_of_its_true_radial_and_angular_quotient_chart_and_the_literal_physical_inverse_radius
