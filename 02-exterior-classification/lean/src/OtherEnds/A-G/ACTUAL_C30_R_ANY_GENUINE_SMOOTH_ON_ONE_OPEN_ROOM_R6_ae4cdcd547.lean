import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import GEODESIC_ACTUAL_CHART_CONE_R2
import DOC_ACTUAL_LOCAL_CUT_WRITTEN_GEOMETRY_R3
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

/-- All source-model hypotheses about the inverse readers and the true metric
are paid in *one* actual material chart. No assumptions about the stationary
direction being causal are used: the time observer here is the original
globally specified future observer. -/
theorem ClassificationInput.a_genuine_written_four_dimensional_inverse_room_has_its_own_coordinate_readers_and_its_own_jointly_continuous_original_metric_and_observer
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (p:M)(I:OpenPartialHomeomorph E SpaceTimeModel)(z:E)(iz:z∈I.source)
    (ep:I z∈(extChartAt STModel p).target)
    (ss:ContDiffAt ℝ ∞ I z)(si:ContDiffAt ℝ ∞ I.symm (I z)):
    let e:=extChartAt STModel p
    let Z:=fun x:E=>e.symm (I x)
    let F:=fun x v:E=>Z (x+v)
    let J:=I.symm∘e
    let D:=fun x:E=>mfderiv 𝓘(ℝ,E) STModel (F x) 0
    ∃W:Set E,IsOpen W ∧ z∈W ∧ W⊆I.source ∧ MapsTo I W e.target ∧
      (∀x∈W, F x 0=Z x ∧ J (F x 0)=x ∧
        MDifferentiableAt 𝓘(ℝ,E) STModel (F x) 0 ∧ MDifferentiableAt STModel 𝓘(ℝ,E) J (F x 0) ∧
        Bijective (D x) ∧ HasFDerivAt (J∘F x) (ContinuousLinearMap.id ℝ E) 0 ∧
        ∀u v:E,H.g (F x 0) (D x u) (D x v)=chartB (coordTensor H.g p) (I x) (fderiv ℝ I x u) (fderiv ℝ I x v) ∧
           H.g (F x 0) (D x v) (H.timeDirection (F x 0))=
           chartB (coordTensor H.g p) (I x) (fderiv ℝ I x v) (writtenTime H.timeDirection p (I x))) ∧
      ContinuousOn (fun w:E×E=>H.g (F w.1 0) (D w.1 w.2) (D w.1 w.2)) (W×ˢ(univ:Set E)) ∧
      ContinuousOn (fun w:E×E=>H.g (F w.1 0) (D w.1 w.2) (H.timeDirection (F w.1 0))) (W×ˢ(univ:Set E)):=by
  classical
  intro e Z F J D
  let S0:=fun x:E=>x∈I.source ∧ I x∈e.target ∧ ContDiffAt ℝ 1 I x ∧ ContDiffAt ℝ 1 I.symm (I x)
  have one:ContDiffAt ℝ 1 I z:=ss.of_le (by simp)
  have two:ContDiffAt ℝ 1 I.symm (I z):=si.of_le (by simp)
  have near:∀ᶠ x in 𝓝 z,S0 x:=by
    filter_upwards [I.open_source.eventually_mem iz,ss.continuousAt.tendsto.eventually ((isOpen_extChartAt_target p).eventually_mem ep),
      one.eventually (by simp),ss.continuousAt.tendsto.eventually (two.eventually (by simp))] with x a b c d
    exact ⟨a,b,c,d⟩
  obtain ⟨W,WP,wo,zw⟩:=_root_.mem_nhds_iff.mp near
  have prop(x:E)(xw:x∈W):S0 x:=WP xw
  have vx(x:E)(xw:x∈W):I x∈e.target:=(prop x xw).2.1
  have first(x:E)(xw:x∈W):
      F x 0=Z x ∧ J (F x 0)=x ∧
      MDifferentiableAt 𝓘(ℝ,E) STModel (F x) 0 ∧ MDifferentiableAt STModel 𝓘(ℝ,E) J (F x 0) ∧
      Bijective (D x) ∧ HasFDerivAt (J∘F x) (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀u v:E,H.g (F x 0) (D x u) (D x v)=chartB (coordTensor H.g p) (I x) (fderiv ℝ I x u) (fderiv ℝ I x v) ∧
           H.g (F x 0) (D x v) (H.timeDirection (F x 0))=
           chartB (coordTensor H.g p) (I x) (fderiv ℝ I x v) (writtenTime H.timeDirection p (I x)):=by
    obtain ⟨ix,ey,id1,in1⟩:=prop x xw
    let shift:=fun h:E=>x+h
    have sz:shift 0=x:=add_zero _
    have sh:HasFDerivAt shift (ContinuousLinearMap.id ℝ E) 0:=(hasFDerivAt_id 0).const_add x
    have f0:F x 0=Z x:=congrArg Z sz
    have base:J (F x 0)=x:=by rw [f0];change I.symm (e (e.symm (I x)))=x;rw [e.right_inv ey,I.left_inv ix]
    have zero:HasFDerivAt (I∘shift) (fderiv ℝ I x) 0:=by
      have sig:HasFDerivAt I (fderiv ℝ I x) (shift 0):=by rw [sz];exact (id1.differentiableAt (by simp)).hasFDerivAt
      simpa only [ContinuousLinearMap.comp_id] using sig.comp 0 sh
    have ed:MDifferentiableAt STModel STModel e.symm (I x):=by
      have w:ContMDiffOn STModel STModel 1 e.symm e.target:=contMDiffOn_extChartAt_symm p
      exact (w.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ey)).mdifferentiableAt (by simp)
    have ed0:MDifferentiableAt STModel STModel e.symm ((I∘shift) 0):=by simpa only [Function.comp_apply,sz] using ed
    have zm:MDifferentiableAt 𝓘(ℝ,E) STModel (I∘shift) 0:=mdifferentiableAt_iff_differentiableAt.mpr zero.differentiableAt
    have fs:MDifferentiableAt 𝓘(ℝ,E) STModel (F x) 0:=ed0.comp 0 zm
    have src:F x 0∈e.source:=by rw [f0];exact e.symm.map_source ey
    have ez:e (F x 0)=I x:=by rw [f0];exact e.right_inv ey
    have em:MDifferentiableAt STModel STModel e (F x 0):=
      (contMDiffAt_extChartAt' (n:=1) (by simpa only [e,extChartAt_source] using src)).mdifferentiableAt (by simp)
    have invm:MDifferentiableAt STModel 𝓘(ℝ,E) I.symm (e (F x 0)):=by
      rw [ez];exact mdifferentiableAt_iff_differentiableAt.mpr (in1.differentiableAt (by simp))
    have jm:MDifferentiableAt STModel 𝓘(ℝ,E) J (F x 0):=invm.comp _ em
    let P:=mfderiv STModel STModel e.symm (I x)
    have col(v:E):D x v=P (fderiv ℝ I x v):=by
      change (mfderiv 𝓘(ℝ,E) STModel (e.symm∘(I∘shift)) 0) v=_
      rw [mfderiv_comp 0 ed0 zm,mfderiv_eq_fderiv,zero.fderiv]
      change mfderiv STModel STModel e.symm (I (shift 0)) (fderiv ℝ I x v)=_
      rw [sz]
    have li:I.symm ∘ I=ᶠ[𝓝 x] id:=(I.open_source.eventually_mem ix).mono (fun u hu=>I.left_inv hu)
    have ri:I ∘ I.symm=ᶠ[𝓝 (I x)] id:=(I.open_target.eventually_mem (I.map_source ix)).mono (fun u hu=>I.right_inv hu)
    have left:(fderiv ℝ I.symm (I x)).comp (fderiv ℝ I x)=ContinuousLinearMap.id ℝ E:=by
      rw [←fderiv_comp x (in1.differentiableAt (by simp)) (id1.differentiableAt (by simp)),li.fderiv_eq,fderiv_id]
    have right:(fderiv ℝ I x).comp (fderiv ℝ I.symm (I x))=ContinuousLinearMap.id ℝ SpaceTimeModel:=by
      have reg:DifferentiableAt ℝ I (I.symm (I x)):=by rw [I.left_inv ix];exact id1.differentiableAt (by simp)
      have eq:=fderiv_comp (I x) reg (in1.differentiableAt (by simp))
      rw [I.left_inv ix,ri.fderiv_eq,fderiv_id] at eq
      exact eq.symm
    have lin:LeftInverse (fderiv ℝ I.symm (I x)) (fderiv ℝ I x):=fun v=>congrArg (fun A:E→L[ℝ]E=>A v) left
    have rin:RightInverse (fderiv ℝ I.symm (I x)) (fderiv ℝ I x):=fun v=>congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A v) right
    have db:Bijective (D x):=by
      rw [show (D x:E→SpaceTimeModel)=P∘(fderiv ℝ I x) from funext col]
      exact (actualWrittenInverseDerivative_bijective p (I x) ey).comp ⟨lin.injective,rin.surjective⟩
    have shloc:Tendsto shift (𝓝 0) (𝓝 x):=sz ▸ sh.continuousAt.tendsto
    have read:J∘F x=ᶠ[𝓝 0] shift:=by
      filter_upwards [shloc.eventually (wo.eventually_mem xw)] with v hv
      change I.symm (e (e.symm (I (shift v))))=shift v
      rw [e.right_inv (vx _ hv),I.left_inv (prop _ hv).1]
    refine ⟨f0,base,fs,jm,db,sh.congr_of_eventuallyEq read,?_⟩
    intro u v
    have g:=chartB_physical H.g p (I x) (fderiv ℝ I x u) (fderiv ℝ I x v)
    have h:=chartB_physical H.g p (I x) (fderiv ℝ I x v) (writtenTime H.timeDirection p (I x))
    have co:=writtenTime_read H.timeDirection p (I x) ey
    change P (writtenTime H.timeDirection p (I x))=H.timeDirection (Z x) at co
    change chartB (coordTensor H.g p) (I x) (fderiv ℝ I x v) (writtenTime H.timeDirection p (I x)) = H.g (Z x) (P (fderiv ℝ I x v)) (P (writtenTime H.timeDirection p (I x))) at h
    rw [co] at h
    constructor
    · rw [col,col]
      exact (congrArg (fun m:M=>H.g m (P (fderiv ℝ I x u)) (P (fderiv ℝ I x v))) f0).trans g.symm
    · rw [col]
      exact (congrArg (fun m:M=>H.g m (P (fderiv ℝ I x v)) (H.timeDirection m)) f0).trans h.symm
  let B:=chartB (coordTensor H.g p)
  let V:=writtenTime H.timeDirection p
  have dcont:ContinuousOn (fderiv ℝ I) W:=by
    intro x xw
    exact (((prop x xw).2.2.1.fderiv_right (m:=0) (by simp)).continuousAt).continuousWithinAt
  have cI:ContinuousOn I W:=fun x xw=>(prop x xw).2.2.1.continuousAt.continuousWithinAt
  let C:=W×ˢ(univ:Set E)
  have pr:MapsTo (Prod.fst:E×E→E) C W:=fun _ h=>h.1
  have cv:ContinuousOn (fun w:E×E=>fderiv ℝ I w.1 w.2) C:=
    (dcont.comp continuous_fst.continuousOn pr).clm_apply continuous_snd.continuousOn
  have cB:ContinuousOn (fun w:E×E=>B (I w.1)) C:=
    ((actualChartB_smooth H.g H.g_smooth p).continuousOn.comp cI (fun x hx=>vx x hx)).comp continuous_fst.continuousOn pr
  have cV:ContinuousOn (fun w:E×E=>V (I w.1)) C:=
    ((H.direction_continuous p).comp cI (fun x hx=>vx x hx)).comp continuous_fst.continuousOn pr
  refine ⟨W,wo,zw,fun _ hx=>(prop _ hx).1,fun x hx=>vx x hx,first,?_,?_⟩
  · exact ((cB.clm_apply cv).clm_apply cv).congr (fun w hw=>((first w.1 hw.1).2.2.2.2.2.2 w.2 w.2).1)
  · exact ((cB.clm_apply cv).clm_apply cV).congr (fun w hw=>((first w.1 hw.1).2.2.2.2.2.2 w.2 w.2).2)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_genuine_written_four_dimensional_inverse_room_has_its_own_coordinate_readers_and_its_own_jointly_continuous_original_metric_and_observer
