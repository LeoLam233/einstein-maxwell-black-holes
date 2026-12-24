import C30RSeatEndsTwoIndependentOrdinaryWritersOfTheSamePhysicalObserverNormalizedEdgeHaveIdenticalAngularConnectionsAfterPullbackByTheirOwnCoordinateChangeR3
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The chosen physical coordinates can be centred independently at every
registered label. The neighborhoods carrying the exact original phase may also
shrink separately with the centre; no uniform null tube or global smooth
spacetime mark is postulated. A single angular covector is reconstructed on
the manifold and agrees with EVERY native local connection near its centre. -/
theorem genuine_normal_connection_in_the_physical_writers_of_one_observer_normalized_ordinary_section_has_a_single_intrinsic_angular_covector
 {Y X:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][TopologicalSpace X][ChartedSpace Y X][IsManifold 𝓘(ℝ,Y) ∞ X]
 (H:ClassificationInput (M:=M) (S:=S))(Z:X→M×SpaceTimeModel)
 (p:X→M)(e:X→OpenPartialHomeomorph X Y)(charts:∀i,chartAt Y i=e i)
 (j K:X→Y→SpaceTimeModel)(η:X→Y→Y→L[ℝ]ℝ)
 (written:∀i:X,∀ᶠ y:Y in 𝓝 (e i i),
   j i y∈(extChartAt STModel (p i)).target ∧ phaseOut (p i) (j i y,K i y)=Z ((e i).symm y) ∧
   DifferentiableAt ℝ (j i) y ∧ DifferentiableAt ℝ (K i) y ∧ K i y≠0 ∧
   ∀u:Y,normCutPullNabla (coordTensor H.g (p i)) (j i) (K i) y u=η i y u • K i y):
 let I:=𝓘(ℝ,Y)
 ∃connCov:X→Y→L[ℝ]ℝ,∀i:X,∀ᶠ y:Y in 𝓝 (e i i),
   η i y=(connCov ((e i).symm y)).comp (mfderiv I I (e i).symm y) ∧
   connCov ((e i).symm y)=(η i y).comp (mfderiv I I (e i) ((e i).symm y)):=by
  classical
  intro I
  let connCov:X→Y→L[ℝ]ℝ:=fun x:X=>(η x (e x x)).comp (mfderiv I I (e x) x)
  have atx(i:X):i∈(e i).source:=(charts i) ▸ mem_chart_source _ _
  have fd(i x:X)(h:x∈(e i).source):MDifferentiableAt I I (e i) x:=by
    have g:ContMDiffAt I I ∞ (e i) x:=by
      rw [←charts i] at h ⊢;exact (contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_source.mem_nhds h)
    exact g.mdifferentiableAt (by simp)
  have bd(i:X)(y:Y)(h:y∈(e i).target):MDifferentiableAt I I (e i).symm y:=by
    have g:ContMDiffAt I I ∞ (e i).symm y:=by
      rw [←charts i] at h ⊢;exact (contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_target.mem_nhds h)
    exact g.mdifferentiableAt (by simp)
  refine ⟨connCov,?_⟩
  intro i
  filter_upwards [(e i).open_target.mem_nhds ((e i).map_source (atx i)),eventually_eventually_nhds.mpr (written i)] with y yt near
  let x:=(e i).symm y
  let f: Y→Y:=e x∘(e i).symm
  have fy:f y=e x x:=rfl
  have bc:=bd i y yt
  have fa:=fd x x (atx x)
  have fM:MDifferentiableAt I I f y:=fa.comp y bc
  have ft:Tendsto f (𝓝 y) (𝓝 (e x x)):=fM.continuousAt.tendsto
  have cv:Tendsto (e i).symm (𝓝 y) (𝓝 x):=bc.continuousAt.tendsto
  have sj:=near.self_of_nhds
  have jk:∀ᶠ z:Y in 𝓝 y,j i z∈(extChartAt STModel (p i)).target ∧
      j x (f z)∈(extChartAt STModel (p x)).target ∧
      phaseOut (p i) (j i z,K i z)=phaseOut (p x) (j x (f z),K x (f z)):=by
    filter_upwards [near,ft.eventually (written x),cv.eventually ((e x).open_source.mem_nhds (atx x))] with z one two root
    refine ⟨one.1,two.1,one.2.1.trans ?_⟩
    rw [two.2.1,show (e x).symm (f z)=(e i).symm z from (e x).left_inv root]
  have tj:=(written x).self_of_nhds
  have fee:=the_actual_original_angular_connection_of_one_physical_phase_agrees_on_two_independent_writers_of_the_same_observer_marked_edge
    H (p i) (p x) (j i) (K i) (j x) (K x) f y (η i y) (η x (e x x)) sj.2.2.1 sj.2.2.2.1 tj.2.2.1 tj.2.2.2.1
    (mdifferentiableAt_iff_differentiableAt.mp fM) sj.2.2.2.2.1 jk sj.2.2.2.2.2 tj.2.2.2.2.2
  have df:fderiv ℝ f y=(mfderiv I I (e x) x).comp (mfderiv I I (e i).symm y):=by
    rw [←mfderiv_eq_fderiv (f:=f)];exact mfderiv_comp y fa bc
  have forward:=fd i x ((e i).map_target yt)
  have rem:(e i) x=y:=(e i).right_inv yt
  have bl:((e i).symm∘(e i))=ᶠ[𝓝 x]id:=by
    filter_upwards [(e i).open_source.mem_nhds ((e i).map_target yt)] with z hz using (e i).left_inv hz
  have br:MDifferentiableAt I I (e i).symm ((e i) x):=rem.symm ▸ bc
  have cancel:(mfderiv I I (e i).symm y).comp (mfderiv I I (e i) x)=ContinuousLinearMap.id ℝ Y:=by
    have t:=bl.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_comp x br forward,mfderiv_id,rem] at t;exact t
  have eq:η i y=(connCov x).comp (mfderiv I I (e i).symm y):=by rw [fee,df];rfl
  refine ⟨eq,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have restore:=congrArg (fun L:Y→L[ℝ]Y=>L v) cancel
  change mfderiv I I (e i).symm y (mfderiv I I (e i) x v)=v at restore
  have scalar:=congrArg (fun L:Y→L[ℝ]ℝ=>L (mfderiv I I (e i) x v)) eq
  change η i y (mfderiv I I (e i) x v)=connCov x (mfderiv I I (e i).symm y (mfderiv I I (e i) x v)) at scalar
  change connCov x v=η i y (mfderiv I I (e i) x v)
  exact (congrArg (connCov x) restore.symm).trans scalar.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuine_normal_connection_in_the_physical_writers_of_one_observer_normalized_ordinary_section_has_a_single_intrinsic_angular_covector