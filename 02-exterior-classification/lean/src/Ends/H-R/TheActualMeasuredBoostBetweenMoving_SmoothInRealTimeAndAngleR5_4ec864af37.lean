import C30RSeatEndsTheRealObserverMakesTheNormalizedMovingCornerFrameSmoothThroughoutOneRoom
import STATIONARY_WRITTEN_CHART_CORE_R3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem smooth_argument_read {D E F V U:Type*}[TopologicalSpace D][NormedAddCommGroup V][NormedSpace ℝ V][TopologicalSpace U][ChartedSpace U D]
    {I:ModelWithCorners ℝ V U}
    [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    {x:D}{L:D→E→L[ℝ]F}{u:D→E}
    (l:ContMDiffAt I 𝓘(ℝ,E→L[ℝ]F) ∞ L x)(a:ContMDiffAt I 𝓘(ℝ,E) ∞ u x):
    ContMDiffAt I 𝓘(ℝ,F) ∞ (fun y=>L y (u y)) x:=by
  let app:=fun z:(E→L[ℝ]F)×E=>z.1 z.2
  have eval:ContDiff ℝ ∞ app:=contDiff_fst.clm_apply contDiff_snd
  have m:ContMDiff 𝓘(ℝ,(E→L[ℝ]F)×E) 𝓘(ℝ,F) ∞ app:=contMDiff_iff_contDiff.mpr eval
  exact (m _).comp x (l.prodMk_space a)

/-- The multiplicative cocycle appearing in the actual normal exponential
is itself smooth in BOTH stationary time and the physical material angle.
The formula differentiates the original joint spacetime flow in its spatial
slot; the source and recipient use independent physical charts. -/
theorem the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]
    (H:ClassificationInput (M:=M) (S:=S))(q:X→M)(P:ℝ→X→X)(k n:X→SpaceTimeModel)(U:Set X)
    (qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q)
    (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×X=>P z.1 z.2))
    (phys:∀t x,q (P t x)=H.flow.eval t (q x))
    (reg:∀x∈U,ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,SpaceTimeModel) ∞ (fun y=>chartForward (q x) (q y) (k y)) x ∧
      ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,SpaceTimeModel) ∞ (fun y=>chartForward (q x) (q y) (n y)) x):
    ∀z:ℝ×X,z.2∈U→P z.1 z.2∈U→ContMDiffAt (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞
      (fun w:ℝ×X=>2*H.g (q (P w.1 w.2)) (H.framePush w.1 (q w.2) (k w.2)) (n (P w.1 w.2))) z:=by
  classical
  intro z sz tz
  let I:=𝓘(ℝ,ℝ×ℝ);let J:=RModel.prod I;let A:=𝓘(ℝ,SpaceTimeModel)
  let D:=ℝ×SpaceTimeModel;let dI:=𝓘(ℝ,D)
  let src:=q z.2;let dst:=q (P z.1 z.2);let e:=extChartAt STModel src;let f:=extChartAt STModel dst
  let p:=fun w:ℝ×X=>P w.1 w.2;let loc:=fun w:ℝ×X=>q (p w)
  let uv:=fun w:ℝ×X=>(w.1,e (q w.2))
  let G:=fun a:D=>f (H.flow.eval a.1 (e.symm a.2))
  let inV:=fun w:ℝ×X=>((0:ℝ),chartForward src (q w.2) (k w.2))
  let V:=fun w:ℝ×X=>fderiv ℝ G (uv w) (inV w)
  let N:=fun w:ℝ×X=>chartForward dst (loc w) (n (p w))
  let h:=chartB (coordTensor H.g dst)
  have src0:q z.2∈e.source:=mem_extChartAt_source _
  have dst0:loc z∈f.source:=mem_extChartAt_source _
  have qs0:ContMDiffAt J STModel ∞ (fun w:ℝ×X=>q w.2) z:=(qs.comp contMDiff_snd) z
  have ds0:ContMDiffAt J STModel ∞ loc z:=(qs.comp ps) z
  have es0:ContMDiffAt STModel A ∞ e (q z.2):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src0)
  have fs0:ContMDiffAt STModel A ∞ f (loc z):=contMDiffAt_extChartAt' (by simpa only [f,extChartAt_source] using dst0)
  have coord:ContMDiffAt J dI ∞ uv z:=contMDiffAt_fst.prodMk_space (es0.comp z qs0)
  have field:ContMDiffAt J dI ∞ inV z:=contMDiffAt_const.prodMk_space ((reg z.2 sz).1.comp z contMDiffAt_snd)
  have incoming:ContMDiffAt J A ∞ N z:=(reg (p z) tz).2.comp z (ps z)
  have sph:∀ᶠ w:ℝ×X in 𝓝 z,q w.2∈e.source ∧ loc w∈f.source:=(qs0.continuousAt.eventually ((isOpen_extChartAt_source src).mem_nhds src0)).and (ds0.continuousAt.eventually ((isOpen_extChartAt_source dst).mem_nhds dst0))
  have pG(w:ℝ×X)(sw:q w.2∈e.source)(tw:loc w∈f.source):ContDiffAt ℝ ∞ G (uv w):=by
    have a0:(uv w).2∈e.target:=e.map_source sw
    have ea:e.symm ((uv w).2)=q w.2:=e.left_inv sw
    have fs:H.flow.eval (uv w).1 (e.symm (uv w).2)∈f.source:=by rw [ea];exact (phys w.1 w.2) ▸ tw
    have fm:ContMDiffAt STModel A ∞ f (H.flow.eval (uv w).1 (e.symm (uv w).2)):=contMDiffAt_extChartAt' (by simpa only [f,extChartAt_source] using fs)
    have es:ContMDiffAt A STModel ∞ e.symm ((uv w).2):=(contMDiffOn_extChartAt_symm src _ a0).contMDiffAt ((isOpen_extChartAt_target src).mem_nhds a0)
    have fst0:ContMDiffAt dI RModel ∞ Prod.fst (uv w):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have snd0:ContMDiffAt dI A ∞ Prod.snd (uv w):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    let u : D → ℝ×M := fun a => (a.1,e.symm a.2)
    have arg : ContMDiffAt dI (RModel.prod STModel) ∞ u (uv w) :=
      fst0.prodMk (es.comp (uv w) snd0)
    let action : (ℝ×M) → M := fun a => H.flow.eval a.1 a.2
    have act : ContMDiffAt (RModel.prod STModel) STModel ∞ action (u (uv w)) :=
      H.flow_smooth (u (uv w))
    have motion : ContMDiffAt dI STModel ∞ (action ∘ u) (uv w) := act.comp (uv w) arg
    have writ : ContMDiffAt dI A ∞ ((f : M→SpaceTimeModel) ∘ (action ∘ u)) (uv w) :=
      fm.comp (uv w) motion
    exact contMDiffAt_iff_contDiffAt.mp writ
  have S₀:=pG z src0 dst0
  have deriv:ContMDiffAt J 𝓘(ℝ,D→L[ℝ]SpaceTimeModel) ∞ (fun w=>fderiv ℝ G (uv w)) z:=
    (contMDiffAt_iff_contDiffAt.mpr (S₀.fderiv_right (m:=∞) (by simp))).comp z coord
  have vel:ContMDiffAt J A ∞ V z:=smooth_argument_read deriv field
  have ht:ContDiffAt ℝ ∞ h (f (loc z)):= (actualChartB_smooth H.g H.g_smooth dst).contDiffAt ((isOpen_extChartAt_target dst).mem_nhds (f.map_source dst0))
  have hm : ContMDiffAt A 𝓘(ℝ,ChartBilinear) ∞ h (f (loc z)) :=
    contMDiffAt_iff_contDiffAt.mpr ht
  have fsr : ContMDiffAt J A ∞ ((f : M→SpaceTimeModel) ∘ loc) z := fs0.comp z ds0
  have metric : ContMDiffAt J 𝓘(ℝ,ChartBilinear) ∞ (h ∘ ((f : M→SpaceTimeModel) ∘ loc)) z :=
    hm.comp z fsr
  have result:ContMDiffAt J RModel ∞ (fun w:ℝ×X=>2*h (f (loc w)) (V w) (N w)) z:=contMDiffAt_const.mul (smooth_argument_read (smooth_argument_read metric vel) incoming)
  apply result.congr_of_eventuallyEq
  filter_upwards [sph] with w r
  obtain ⟨sw,tw⟩:=r
  let t:=w.1;let m:=q w.2;let m':=loc w
  have to':m'=H.flow.eval t m:=phys _ _
  have diff:MDifferentiableAt STModel STModel (H.flow.eval t) m:=((H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)) m).mdifferentiableAt (by simp)
  have ev:e.symm (e m)=m:=e.left_inv sw
  have df:MDifferentiableAt STModel STModel (H.flow.eval t) (e.symm (e m)):=ev.symm ▸ diff
  have good:H.flow.eval t (e.symm (e m))∈(chartAt SpaceTimeModel dst).source:=by rw [ev,←to'];simpa only [f,extChartAt_source] using tw
  let k':=chartForward src m (k w.2)
  have mchain:=writtenChart_actual_chain (H.flow.eval t) src dst (e m) k' (e.map_source sw) df good
  have actualChain:fderiv ℝ (f∘((H.flow.eval t)∘e.symm)) (e m) k'=
      mfderiv STModel A f (H.flow.eval t (e.symm (e m)))
        (mfderiv STModel STModel (H.flow.eval t) (e.symm (e m)) (mfderiv A STModel e.symm (e m) k')):=by
    calc
      _ = mfderiv A A (f∘((H.flow.eval t)∘e.symm)) (e m) k' := by
        exact congrArg (fun L:SpaceTimeModel→L[ℝ]SpaceTimeModel=>L k') (mfderiv_eq_fderiv (f:=f∘((H.flow.eval t)∘e.symm)) (x:=e m)).symm
      _ = _ :=mchain
  have dJ:=jointChartSpatialDifferential_eq_slice G t (e m) k' ((pG w sw tw).differentiableAt (by simp))
  have ext:V w=chartForward dst m' (H.framePush t m (k w.2)):=by
    change fderiv ℝ G (t,e m) (0,k')=_
    rw [←dJ]
    change fderiv ℝ (f∘((H.flow.eval t)∘e.symm)) (e m) k'=_
    rw [actualChain]
    change chartForward dst (H.flow.eval t (e.symm (e m))) (H.framePush t (e.symm (e m)) (mfderiv A STModel e.symm (e m) k'))=_
    rw [ev,←to']
    exact congrArg (fun v:SpaceTimeModel=>chartForward dst m' (H.framePush t m v)) (physicalTangent_chart_right_inverse_at_source src m sw (k w.2))
  change 2*H.g m' (H.framePush t m (k w.2)) (n (p w))=2*h (f m') (V w) (N w)
  rw [ext,chartB_read_at_source H.g dst m' tw,chartBackward_forward dst m' tw (H.framePush t m (k w.2)),show chartBackward dst m' (N w)=n (p w) from chartBackward_forward dst m' tw _]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint
