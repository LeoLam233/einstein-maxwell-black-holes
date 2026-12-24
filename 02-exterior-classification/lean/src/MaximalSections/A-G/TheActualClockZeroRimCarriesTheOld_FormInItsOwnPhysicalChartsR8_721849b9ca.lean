import C30RTod5OneLiteralPhysicalAngularCutOfTheOldClockHasItsOwnPositiveScreenBeforeAnyHorizontalGraphR2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
import TOD2_REALIZATION_ACTUAL_RESTRICT_OPEN_EXTENSION_SMOOTH_WITH_EXACT_MFDERIV_R2_M1

namespace EMClassification.Tod4
open Set Function Filter Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance ConverseGlue
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]

/-- Pull back the actual smooth tensor, without first writing one
Euclidean chart around the whole physical angle body. -/
def c30rTod5RealWrittenPhysicalAngularGram (g:MetricField M)(J:E→M)(z:E):E→L[ℝ]E→L[ℝ]ℝ:=
  let L : E→L[ℝ]SpaceTimeModel := mfderiv 𝓘(ℝ,E) STModel J z
  let G : SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ := g (J z)
  G.bilinearComp L L

theorem c30rTod5_a_smooth_actual_physical_angular_writer_pulls_back_the_same_full_smooth_tensor
    (g:MetricField M)(gs:SmoothTwoTensor g)(J:E→M)(O:Set E)(Oo:IsOpen O)
    (js:ContMDiffOn 𝓘(ℝ,E) STModel ∞ J O):
    ContDiffOn ℝ ∞ (c30rTod5RealWrittenPhysicalAngularGram g J) O:=by
  intro x hx
  let p:=J x
  let c:=extChartAt STModel p
  let f:E→SpaceTimeModel:=c∘J
  have cx:J x∈c.source:=mem_extChartAt_source p
  have a(z:E)(hz:z∈O)(zs:J z∈c.source):ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,SpaceTimeModel) ∞ f z:=
    (contMDiffAt_extChartAt' (by simpa only [c,extChartAt_source] using zs)).comp z
      (js.contMDiffAt (Oo.mem_nhds hz))
  have U:∀ᶠ z in 𝓝 x,z∈O∧J z∈c.source:=
    (Oo.eventually_mem hx).and ((js.contMDiffAt (Oo.mem_nhds hx)).continuousAt.eventually
      ((isOpen_extChartAt_source p).mem_nhds cx))
  have fs:ContDiffAt ℝ ∞ f x:=contMDiffAt_iff_contDiffAt.mp (a x hx cx)
  have ds:ContDiffAt ℝ ∞ (fderiv ℝ f) x:=fs.fderiv_right (by simp)
  have b0:ContDiffAt ℝ ∞ (chartB (coordTensor g p)) (f x):=
    (actualChartB_smooth g gs p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (c.map_source cx))
  have bs:ContDiffAt ℝ ∞ (chartB (coordTensor g p)∘f) x:=b0.comp x fs
  let Bpre:(E→L[ℝ]SpaceTimeModel)→L[ℝ]((SpaceTimeModel→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ)):=
    (ContinuousLinearMap.compL ℝ E SpaceTimeModel ℝ).flip
  let left:E→E→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=fun z=>(chartB (coordTensor g p) (f z)).comp (fderiv ℝ f z)
  let right:E→(SpaceTimeModel→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ):=fun z=>Bpre (fderiv ℝ f z)
  have ls:ContDiffAt ℝ ∞ left x:=bs.clm_comp ds
  have pre:ContDiff ℝ ∞ (fun A:E→L[ℝ]SpaceTimeModel=>Bpre A):=by
    have lin:IsLinearMap ℝ (fun A:E→L[ℝ]SpaceTimeModel=>Bpre A):=
      ⟨fun x y=>Bpre.map_add x y,fun c x=>Bpre.map_smul c x⟩
    have hb:IsBoundedLinearMap ℝ (fun A:E→L[ℝ]SpaceTimeModel=>Bpre A):=by
      apply lin.with_bound 1
      intro A
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound (Bpre A) (norm_nonneg A)
      intro P
      change ‖P.comp A‖≤‖A‖ * ‖P‖
      rw [mul_comm]
      exact P.opNorm_comp_le A
    exact IsBoundedLinearMap.contDiff (𝕜:=ℝ)
      (E:=E→L[ℝ]SpaceTimeModel) (F:=(SpaceTimeModel→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ))
      (n:=∞) hb
  have rs:ContDiffAt ℝ ∞ right x:=pre.contDiffAt.comp x ds
  have P:ContDiffAt ℝ ∞ (fun z=>(right z).comp (left z)) x:=rs.clm_comp ls
  have form:(fun z=>(right z).comp (left z))=
      (fun z=>(chartB (coordTensor g p) (f z)).bilinearComp (fderiv ℝ f z) (fderiv ℝ f z)):=by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have sm:=form ▸ P
  have loc:(fun z=>(chartB (coordTensor g p) (f z)).bilinearComp (fderiv ℝ f z) (fderiv ℝ f z))
      =ᶠ[𝓝 x] c30rTod5RealWrittenPhysicalAngularGram g J:=by
    filter_upwards [U] with z Z
    have j:=js.contMDiffAt (Oo.mem_nhds Z.1)
    have here:J=ᶠ[𝓝 z](c.symm∘f):=by
      filter_upwards [j.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds Z.2)] with y hy
      exact (c.left_inv hy).symm
    let L:=mfderiv STModel STModel c.symm (f z)
    have difc:MDifferentiableAt STModel STModel c.symm (f z):=
      ((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (c.map_source Z.2))).mdifferentiableAt (by simp)
    have dif:= (a z Z.1 Z.2).mdifferentiableAt (by simp)
    have JD:mfderiv 𝓘(ℝ,E) STModel J z=L ∘L fderiv ℝ f z:=by
      calc
        _=mfderiv 𝓘(ℝ,E) STModel (c.symm∘f) z:=by
          apply ContinuousLinearMap.ext
          intro w
          exact congrArg (fun P:E→L[ℝ]SpaceTimeModel=>P w) (here.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=STModel))
        _=_:=by rw [mfderiv_comp (I:=𝓘(ℝ,E)) (I':=STModel) (I'':=STModel) z difc dif,mfderiv_eq_fderiv]
    ext u v
    change chartB (coordTensor g p) (f z) ((fderiv ℝ f z) u) ((fderiv ℝ f z) v)=
      g (J z) ((mfderiv 𝓘(ℝ,E) STModel J z) u) ((mfderiv 𝓘(ℝ,E) STModel J z) v)
    rw [JD]
    let B₀:ChartBilinear:=g (c.symm (f z))
    let B:ChartBilinear := B₀.bilinearComp L L
    exact (norm_chartB_eq_bilinear_from_same_axes _ _ _ _ B (fun i j=>rfl)).trans (by
      change g (c.symm (f z)) (L ((fderiv ℝ f z) u)) (L ((fderiv ℝ f z) v))=_
      rw [show c.symm (f z)=J z from c.left_inv Z.2]
      rfl)
  exact (sm.congr_of_eventuallyEq loc.symm).contDiffWithinAt

/-- The written angular Gram transforms by the actual angular
Jacobian. This is the germ of the very same spacetime map, not a
separately posited matching of two radiation screens. -/
theorem c30rTod5_the_same_physical_rim_metric_transforms_by_its_literal_angular_jacobian
    (g:MetricField M)(J:E→M)(K:F→M)(φ:E→F)(z:E)
    (eq:J=ᶠ[𝓝 z](K∘φ))
    (ks:MDifferentiableAt 𝓘(ℝ,F) STModel K (φ z))(fs:DifferentiableAt ℝ φ z):
    ∀u v,c30rTod5RealWrittenPhysicalAngularGram g K (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v)=
      c30rTod5RealWrittenPhysicalAngularGram g J z u v:=by
  have jd:mfderiv 𝓘(ℝ,E) STModel J z=(mfderiv 𝓘(ℝ,F) STModel K (φ z))∘L fderiv ℝ φ z:=by
    calc
      _=mfderiv 𝓘(ℝ,E) STModel (K∘φ) z:=by
        apply ContinuousLinearMap.ext
        intro w
        exact congrArg (fun P:E→L[ℝ]SpaceTimeModel=>P w) (eq.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=STModel))
      _=_:=by rw [mfderiv_comp (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,F)) z ks fs.mdifferentiableAt,mfderiv_eq_fderiv]
  intro u v
  change g (K (φ z)) ((mfderiv 𝓘(ℝ,F) STModel K (φ z)) (fderiv ℝ φ z u))
    ((mfderiv 𝓘(ℝ,F) STModel K (φ z)) (fderiv ℝ φ z v))=
    g (J z) ((mfderiv 𝓘(ℝ,E) STModel J z) u) ((mfderiv 𝓘(ℝ,E) STModel J z) v)
  rw [jd,eq.self_of_nhds]
  rfl

/-- The actual angular rim of the zero level of the matched time
starts from its unchanged physical orbit chart. Its explicit left
inverse is the angular coordinate of the same product inverse. -/
theorem c30rTod5_every_actual_log_rim_has_the_true_smooth_immersed_old_clock_zero_angular_writer_and_its_positive_original_metric
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(t:M→ℝ)
    (ms:ContMDiffOn STModel RModel ∞ t H.outside)
    (future:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
       0<actualStationaryRealTangent (mfderiv STModel RModel t p v))
    (time:∀p:H.actualOutsideOpen,N.product.symm p=(t p.val,H.actualOrbitProjection p))
    {Y:Type*}[TopologicalSpace Y][ChartedSpace F Y]
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y))(l a:ℝ)(la:l<a)
    (target:e.target=Ioi l×ˢ(univ:Set Y))
    (es:letI:=H.actualOrbitChartedSpace; ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,F)) ∞ e e.source)
    (ei:letI:=H.actualOrbitChartedSpace; ContMDiffOn (RModel.prod 𝓘(ℝ,F)) CutModel ∞ e.symm e.target)
    (θ:OpenPartialHomeomorph Y E)
    (θs:ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ θ θ.source)
    (θi:ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ θ.symm θ.target):
    let J:E→M:=fun z=>(N.product (0,e.symm (a,θ.symm z))).val
    let G:=c30rTod5RealWrittenPhysicalAngularGram H.g J
    ContMDiffOn 𝓘(ℝ,E) STModel ∞ J θ.target ∧
    (∀z∈θ.target,t (J z)=0) ∧
    (∀z∈θ.target,Injective (mfderiv 𝓘(ℝ,E) STModel J z)) ∧
    ContDiffOn ℝ ∞ G θ.target ∧
    ∀z∈θ.target,(∀u v,G z u v=G z v u) ∧ ∀u,u≠0→0<G z u u:=by
  intro J G
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let P:=RModel.prod CutModel
  let A:=RModel.prod 𝓘(ℝ,F)
  let r:E→ℝ×Y:=fun z=>(a,θ.symm z)
  let q:E→Q:=e.symm∘r
  let f:E→ℝ×Q:=fun z=>(0,q z)
  have into:MapsTo r θ.target e.target:=by
    intro z hz
    rw [target]
    exact ⟨la,mem_univ _⟩
  have rs:ContMDiffOn 𝓘(ℝ,E) A ∞ r θ.target:=contMDiffOn_const.prodMk θi
  have qs:ContMDiffOn 𝓘(ℝ,E) CutModel ∞ q θ.target:=ei.comp rs into
  have fs:ContMDiffOn 𝓘(ℝ,E) P ∞ f θ.target:=contMDiffOn_const.prodMk qs
  have js:ContMDiffOn 𝓘(ℝ,E) STModel ∞ J θ.target:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (N.productSmooth.comp_contMDiffOn fs)
  have act:MapsTo J θ.target H.outside:=fun z _=>(N.product (f z)).property
  have z0:∀z∈θ.target,t (J z)=0:=by
    intro z _
    exact (congrArg Prod.fst (time (N.product (f z)))).symm.trans
      (congrArg Prod.fst (N.product.symm_apply_apply _))
  have imm:∀z∈θ.target,Injective (mfderiv 𝓘(ℝ,E) STModel J z):=by
    intro z hz
    let base:=N.product (f z)
    let ext:=originalActualExtendOpenSubtype H.actualOutsideOpen base
    obtain ⟨er,exs,_⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=STModel) H.actualOutsideOpen base
    let pr:M→Q:=fun p=>(N.product.symm (ext p)).2
    have prs:ContMDiffOn STModel CutModel ∞ pr H.outside:=
      (contMDiff_snd.comp N.productInverseSmooth).comp_contMDiffOn exs
    let read:M→E:=fun p=>θ (e (pr p)).2
    have rd(z':E)(hz':z'∈θ.target):pr (J z')=q z':=by
      change (N.product.symm (ext (N.product (f z')).val)).2=_
      rw [show ext (N.product (f z')).val=N.product (f z') from er _,N.product.symm_apply_apply]
    have en:pr (J z)∈e.source:=(rd z hz).symm ▸ e.map_target (into hz)
    have an:(e (pr (J z))).2∈θ.source:=by
      rw [rd z hz,show q z=e.symm (r z) from rfl,e.right_inv (into hz)]
      exact θ.map_target hz
    have Prr:=prs.contMDiffAt (H.actualOutside_isOpen.mem_nhds (act hz))
    have esz:=es.contMDiffAt (e.open_source.mem_nhds en)
    have θsz:=θs.contMDiffAt (θ.open_source.mem_nhds an)
    have sndS:ContMDiff A 𝓘(ℝ,F) ∞ (Prod.snd:ℝ×Y→Y):=contMDiff_snd
    have readMD:MDifferentiableAt STModel 𝓘(ℝ,E) read (J z):=
      (θsz.comp (J z) (sndS.contMDiffAt.comp (J z)
        (esz.comp (J z) Prr))).mdifferentiableAt (by simp)
    have eq:(read∘J)=ᶠ[𝓝 z] id:=by
      filter_upwards [θ.open_target.eventually_mem hz] with w hw
      change θ (e (pr (J w))).2=w
      rw [rd w hw,show q w=e.symm (r w) from rfl,e.right_inv (into hw)]
      exact θ.right_inv hw
    have chain:=mfderiv_comp (I:=𝓘(ℝ,E)) (I':=STModel) (I'':=𝓘(ℝ,E)) z readMD
      ((js.contMDiffAt (θ.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
    have eqD:mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (read∘J) z=ContinuousLinearMap.id ℝ E:=by
      apply ContinuousLinearMap.ext
      intro w
      have h:=congrArg (fun P:E→L[ℝ]E=>P w) (eq.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,E)))
      rw [mfderiv_id] at h
      exact h
    rw [eqD] at chain
    intro u v uv
    calc
      u=(ContinuousLinearMap.id ℝ E) u:=rfl
      _=mfderiv STModel 𝓘(ℝ,E) read (J z) (mfderiv 𝓘(ℝ,E) STModel J z u):=
        congrArg (fun L:E→L[ℝ]E=>L u) chain
      _=mfderiv STModel 𝓘(ℝ,E) read (J z) (mfderiv 𝓘(ℝ,E) STModel J z v):=congrArg _ uv
      _=(ContinuousLinearMap.id ℝ E) v:=(congrArg (fun L:E→L[ℝ]E=>L v) chain).symm
      _=v:=rfl
  refine ⟨js,z0,imm,c30rTod5_a_smooth_actual_physical_angular_writer_pulls_back_the_same_full_smooth_tensor H.g H.g_smooth J θ.target θ.open_target js,?_⟩
  intro x hx
  have price:=c30rTod5_the_literal_clock_zero_angular_writer_has_positive_original_screen_before_any_maximal_or_horizontal_graph
    H t ms future J θ.target θ.open_target js act z0 imm x hx
  constructor
  · intro u v
    exact price.1 u v
  · intro u hu
    exact price.2 u hu
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_smooth_actual_physical_angular_writer_pulls_back_the_same_full_smooth_tensor
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_rim_metric_transforms_by_its_literal_angular_jacobian
#print axioms EMClassification.Tod4.c30rTod5_every_actual_log_rim_has_the_true_smooth_immersed_old_clock_zero_angular_writer_and_its_positive_original_metric
