import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.RestHarmonic Tod3.SpinClifford Matrix
/-- Every given receiving chart can be made positively oriented by restricting
to a genuine open subset and changing coordinates by at most the central
reflection. No volume or metric on the quotient is used to do this. -/
theorem trueReceivingCharts_every_physically_signed_chart_has_a_positive_open_subchart_with_the_actual_jacobian_and_all_its_true_transition_laws
    {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q]
    (sg:OpenPartialHomeomorph Q SpaceModel→SpaceModel→ℝ):
    let good:=fun (c:OpenPartialHomeomorph Q SpaceModel)=>
      ContMDiffOn CutModel NativeSpaceModel ∞ c c.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target
    (∀c,good c→(∀y∈c.target,sg c y*sg c y=1∧sg c=ᶠ[𝓝 y] fun _=>sg c y)∧
      ∀d,good d→∀x∈c.source∩d.source,sg c (c x)*(actualSpatialJacobian (d∘c.symm) (c x)).det=
        sg d (d x)* |(actualSpatialJacobian (d∘c.symm) (c x)).det|)→
    ∃ E:Set (OpenPartialHomeomorph Q SpaceModel),
      (∀c,c∈E↔good c ∧ ∀y∈c.target,sg c y=1)∧
      (∀c,good c→∀q∈c.source,∃e∈E,q∈e.source ∧ e.source⊆c.source ∧
        (∀x,e x=sg c (c q) • c x) ∧ ∀y,e.symm y=c.symm (sg c (c q) • y)) ∧
      (∀q:Q,∃e∈E,q∈e.source) ∧
      ∀e∈E,∀d∈E,let F:=e.symm.trans d
        ContDiffOn ℝ ∞ F F.source ∧ ∀x∈F.source,0<(actualSpatialJacobian F x).det:=by
  intro good geom
  let E:Set (OpenPartialHomeomorph Q SpaceModel):={e|good e∧∀y∈e.target,sg e y=1}
  have near(c:OpenPartialHomeomorph Q SpaceModel)(cg:good c)(q:Q)(qc:q∈c.source):
      ∃e∈E,q∈e.source ∧ e.source⊆c.source ∧ (∀x,e x=sg c (c q) • c x) ∧ ∀y,e.symm y=c.symm (sg c (c q) • y):=by
    let s:=sg c (c q)
    have cv:=geom c cg
    have unit:s*s=1:=(cv.1 _ (c.map_source qc)).1
    have ss:s=1∨s= -1:=by
      have z:(s-1)*(s+1)=0:=by nlinarith [unit]
      rcases mul_eq_zero.mp z with a|b
      · left;linarith
      · right;linarith
    have dble(v:SpaceModel):s • (s • v)=v:=by rw [smul_smul,unit,one_smul]
    let L:SpaceModel→L[ℝ]SpaceModel:=s • ContinuousLinearMap.id ℝ _
    let Z:SpaceModel≃ₜSpaceModel:={
      toFun:=L
      invFun:=L
      left_inv:=dble
      right_inv:=dble
      continuous_toFun:=L.continuous
      continuous_invFun:=L.continuous }
    have room:∀ᶠ x in 𝓝 q,x∈c.source∧sg c (c x)=s:=by
      filter_upwards [c.open_source.eventually_mem qc,
        (c.continuousOn.continuousAt (c.open_source.mem_nhds qc)).tendsto.eventually (cv.1 _ (c.map_source qc)).2] with x hx sx
      exact ⟨hx,sx⟩
    obtain ⟨W,sub,wo,wq⟩:=_root_.mem_nhds_iff.mp room
    let e:=(c.restrOpen W wo).trans Z.toOpenPartialHomeomorph
    have e0:q∈e.source:=⟨⟨qc,wq⟩,mem_univ _⟩
    have es:e.source⊆c.source:=fun _ h=>h.1.1
    have ew:e.source⊆W:=fun _ h=>h.1.2
    have fwd(x:Q):e x=s • c x:=rfl
    have back(y:SpaceModel):e.symm y=c.symm (s • y):=rfl
    have target(y:SpaceModel)(hy:y∈e.target):L y∈c.target:=by
      have r:=congrArg L (e.right_inv hy)
      change s • (s • c (e.symm y))=L y at r
      rw [dble] at r
      exact r ▸ c.map_source (es (e.map_target hy))
    have eg:good e:=by
      constructor
      · have lk:ContMDiff NativeSpaceModel NativeSpaceModel ∞ L:=contMDiff_iff_contDiff.mpr L.contDiff
        exact lk.comp_contMDiffOn (cg.1.mono es)
      · have lk:ContMDiff NativeSpaceModel NativeSpaceModel ∞ L:=contMDiff_iff_contDiff.mpr L.contDiff
        exact cg.2.comp lk.contMDiffOn (fun y hy=>target y hy)
    have localJac(x:Q)(hx:x∈e.source):(actualSpatialJacobian (e∘c.symm) (c x)).det=s:=by
      have hat:(e∘c.symm)=ᶠ[𝓝 (c x)] (L:SpaceModel→SpaceModel):=by
        filter_upwards [c.open_target.eventually_mem (c.map_source (es hx))] with y hy
        change s • c (c.symm y)=s • y
        rw [c.right_inv hy]
      have d:fderiv ℝ (e∘c.symm) (c x)=L:=hat.fderiv_eq.trans L.hasFDerivAt.fderiv
      have mat:actualSpatialJacobian (e∘c.symm) (c x)=s • (1:SpinRealMatrix):=by
        ext i j
        change actualSpatialTransferMatrix _ i j=(s • (1:SpinRealMatrix)) i j
        rw [actual_spatial_transfer_axis,d,Matrix.smul_apply,Matrix.one_apply]
        change s*(endUnitAxis j i)=s*(if i=j then 1 else 0)
        congr 1
        simp [endUnitAxis,eq_comm]
      rw [mat,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
      calc
        s^3=(s*s)*s:=by ring
        _=s:=by rw [unit,one_mul]
    have ep:∀y∈e.target,sg e y=1:=by
      intro y hy
      let x:=e.symm y
      have hx:x∈e.source:=e.map_target hy
      have law:=cv.2 e eg x ⟨es hx,hx⟩
      have sign:sg c (c x)=s:=(sub (ew hx)).2
      rw [sign,localJac x hx,unit,show |s|=1 from ss.elim (fun h=>by rw [h,abs_one]) (fun h=>by rw [h,abs_neg,abs_one]),mul_one] at law
      simpa only [x,e.right_inv hy] using law.symm
    exact ⟨e,⟨eg,ep⟩,e0,es,fwd,back⟩
  refine ⟨E,fun _=>Iff.rfl,near,?_,?_⟩
  · intro q
    let c:OpenPartialHomeomorph Q SpaceModel:=restMassActualNativeIntrinsicOpenChart q
    have cg:good c:=by
      constructor
      · change ContMDiffOn CutModel NativeSpaceModel ∞ (extChartAt CutModel q) (extChartAt CutModel q).source
        rw [extChartAt_source];exact contMDiffOn_extChartAt
      · exact contMDiffOn_extChartAt_symm q
    obtain ⟨e,ep,qe,_⟩:=near c cg q (mem_extChartAt_source q)
    exact ⟨e,ep,qe⟩
  · intro e en d dn F
    have laws(w:SpaceModel)(hw:w∈F.source):ContDiffAt ℝ ∞ F w∧0<(actualSpatialJacobian F w).det:=by
      let v:=e.symm w
      have wp:w∈e.target:=hw.1
      have ve:v∈e.source:=e.map_target wp
      have vd:v∈d.source:=hw.2
      have ev:e v=w:=e.right_inv wp
      have tr:ContDiffAt ℝ ∞ (d∘e.symm) (e v):=rest_mass_actual_native_chart_transition_cinfty e d v ⟨ve,vd⟩ en.1.2 dn.1.1
      have back:ContDiffAt ℝ ∞ (e∘d.symm) (d v):=rest_mass_actual_native_chart_transition_cinfty d e v ⟨vd,ve⟩ dn.1.2 en.1.1
      have compose:((e∘d.symm)∘(d∘e.symm))=ᶠ[𝓝 w] id:=by
        filter_upwards [F.open_source.eventually_mem hw] with y hy
        change e (d.symm (d (e.symm y)))=y
        rw [d.left_inv (show e.symm y∈d.source from hy.2),e.right_inv (show y∈e.target from hy.1)]
      have trw:ContDiffAt ℝ ∞ (d∘e.symm) w:=ev ▸ tr
      have out:(d∘e.symm) w=d v:=rfl
      have b:HasFDerivAt (e∘d.symm) (fderiv ℝ (e∘d.symm) (d v)) ((d∘e.symm) w):=by
        rw [out]
        exact (back.differentiableAt (by simp)).hasFDerivAt
      have jac:=((b.comp w (trw.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq compose.symm).fderiv
      rw [fderiv_id] at jac
      have inj:Injective (fderiv ℝ (d∘e.symm) w):=by
        intro u z eq
        have r:=congrArg (fun K:SpaceModel→L[ℝ]SpaceModel=>K u=K z) jac
        apply r.mpr
        exact congrArg (fderiv ℝ (e∘d.symm) (d v)) eq
      have nz:(actualSpatialJacobian (d∘e.symm) w).det≠0:=by
        rw [actualSpatialJacobian,actual_spatial_transfer_det]
        intro h
        exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr inj)
      have law:=(geom e en.1).2 d dn.1 v ⟨ve,vd⟩
      rw [ev,en.2 w wp,dn.2 _ (d.map_source vd),one_mul,one_mul] at law
      exact ⟨trw,(abs_pos.mpr nz).trans_eq law.symm⟩
    exact ⟨fun w hw=>(laws w hw).1.contDiffWithinAt,fun w hw=>(laws w hw).2⟩
end
end EMClassification
#print axioms EMClassification.trueReceivingCharts_every_physically_signed_chart_has_a_positive_open_subchart_with_the_actual_jacobian_and_all_its_true_transition_laws
