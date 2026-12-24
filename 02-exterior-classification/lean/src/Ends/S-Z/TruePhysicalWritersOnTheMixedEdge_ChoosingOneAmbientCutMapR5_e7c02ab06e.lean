import C30RSeatEndsRiemannianAction
import C30RSeatEndsTrueSeparatedOriginsCarryTheirOwnSmoothAngularKillingIsometries
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
abbrev RealAnglePlane:=ℝ×ℝ

/-- The anchor is the physical cut event on an ordinary patch and the real
bifurcation origin on a corner patch. These may differ on their overlap.
Each writer contributes an actual restriction of H.g on the marked sheet. -/
structure NativeMixedMetricRoom (H:ClassificationInput (M:=M) (S:=S))(E:Type*)[TopologicalSpace E] where
  chart:OpenPartialHomeomorph E RealAnglePlane
  anchor:E→M
  read:M→RealAnglePlane
  write:RealAnglePlane→M
  readAt:∀z∈chart.source,chart z=read (anchor z) ∧ ContMDiffAt STModel 𝓘(ℝ,RealAnglePlane) ∞ read (anchor z)
  writeAt:∀z∈chart.source,write (chart z)=anchor z
  smooth:∀y∈chart.target,ContMDiffAt 𝓘(ℝ,RealAnglePlane) STModel ∞ write y
  positive:∀y∈chart.target,∀v:RealAnglePlane,v≠0→
    0<H.g (write y) (mfderiv 𝓘(ℝ,RealAnglePlane) STModel write y v) (mfderiv 𝓘(ℝ,RealAnglePlane) STModel write y v)

namespace NativeMixedMetricRoom
variable {H:ClassificationInput (M:=M) (S:=S)}{E:Type*}[TopologicalSpace E]
def gram (A:NativeMixedMetricRoom H E)(y v z:RealAnglePlane):ℝ:=
  H.g (A.write y) (mfderiv 𝓘(ℝ,RealAnglePlane) STModel A.write y v) (mfderiv 𝓘(ℝ,RealAnglePlane) STModel A.write y z)

def MatchesAt (A B:NativeMixedMetricRoom H E)(p:E):Prop:=
  let t:=A.chart.symm.trans B.chart;let y:=A.chart p
  ContDiffAt ℝ ∞ t y ∧ ContDiffAt ℝ ∞ t.symm (B.chart p) ∧
    ∀v z:RealAnglePlane,A.gram y v z=B.gram (B.chart p) (fderiv ℝ t y v) (fderiv ℝ t y z)

private theorem transition_is_read_from_the_same_event_germ (A B:NativeMixedMetricRoom H E)(p:E)
    (a:p∈A.chart.source)(b:p∈B.chart.source)(co:A.anchor=ᶠ[𝓝 p]B.anchor):
    let T:=A.chart.symm.trans B.chart;let y:=A.chart p
    (T:RealAnglePlane→RealAnglePlane)=ᶠ[𝓝 y] B.read∘A.write ∧
     A.write=ᶠ[𝓝 y] B.write∘T ∧ ContDiffAt ℝ ∞ T y:=by
  intro T y
  let I:=𝓘(ℝ,RealAnglePlane)
  have cy:y∈A.chart.target:=A.chart.map_source a
  have iv:Tendsto A.chart.symm (𝓝 y) (𝓝 p):=A.chart.left_inv a ▸ (A.chart.symm.continuousAt cy).tendsto
  have both:∀ᶠ u:RealAnglePlane in 𝓝 y,u∈A.chart.target ∧ A.chart.symm u∈B.chart.source ∧ A.anchor (A.chart.symm u)=B.anchor (A.chart.symm u):=by
    filter_upwards [A.chart.open_target.eventually_mem cy,iv.eventually (B.chart.open_source.eventually_mem b),iv.eventually co] with u a b h
    exact ⟨a,b,h⟩
  have wr(u:RealAnglePlane)(h:u∈A.chart.target):A.write u=A.anchor (A.chart.symm u):=by
    have k:=A.writeAt (A.chart.symm u) (A.chart.map_target h)
    rwa [A.chart.right_inv h] at k
  have tg:(T:RealAnglePlane→RealAnglePlane)=ᶠ[𝓝 y] B.read∘A.write:=by
    filter_upwards [both] with u good
    change B.chart (A.chart.symm u)=B.read (A.write u)
    rw [(B.readAt _ good.2.1).1,wr u good.1,good.2.2]
  have wg:A.write=ᶠ[𝓝 y] B.write∘T:=by
    filter_upwards [both] with u good
    change A.write u=B.write (B.chart (A.chart.symm u))
    rw [B.writeAt _ good.2.1,wr u good.1,good.2.2]
  have val:A.write y=B.anchor p:=(A.writeAt _ a).trans co.self_of_nhds
  have sr:ContMDiffAt STModel I ∞ B.read (A.write y):=val.symm ▸ (B.readAt _ b).2
  exact ⟨tg,wg,contMDiffAt_iff_contDiffAt.mp ((sr.comp y (A.smooth y cy)).congr_of_eventuallyEq tg)⟩

/-- Ordinary/ordinary overlaps have the very same cut event; corner/corner
overlaps have the very same transported original origin. Both are smooth
metric overlaps for precisely the same reason, including arbitrary angular
coordinates. A mixed pair does not use this lemma. -/
theorem same_anchor_germ_pays_true_metric_transition (A B:NativeMixedMetricRoom H E)(p:E)
    (a:p∈A.chart.source)(b:p∈B.chart.source)(co:A.anchor=ᶠ[𝓝 p]B.anchor):A.MatchesAt B p:=by
  let I:=𝓘(ℝ,RealAnglePlane)
  let T:=A.chart.symm.trans B.chart
  let y:=A.chart p
  have ty:T y=B.chart p:=congrArg B.chart (A.chart.left_inv a)
  obtain ⟨_,wg,f⟩:=transition_is_read_from_the_same_event_germ A B p a b co
  obtain ⟨_,_,g⟩:=transition_is_read_from_the_same_event_germ B A p b a co.symm
  have bs:=B.smooth (B.chart p) (B.chart.map_source b)
  have bs':ContMDiffAt I STModel ∞ B.write (T y):=ty.symm ▸ bs
  have ts:ContMDiffAt I I ∞ T y:=contMDiffAt_iff_contDiffAt.mpr f
  have jet(v:RealAnglePlane):
      (mfderiv I STModel A.write y v:SpaceTimeModel)=mfderiv I STModel B.write (B.chart p) (fderiv ℝ T y v):=by
    have first : mfderiv I STModel A.write y = mfderiv I STModel (B.write∘T) y := wg.mfderiv_eq
    let leg (s w : RealAnglePlane) : SpaceTimeModel := mfderiv I STModel B.write s w
    have e₀ : (mfderiv I STModel A.write y v : SpaceTimeModel) =
        (mfderiv I STModel (B.write∘T) y v : SpaceTimeModel) :=
      congrArg (fun L : RealAnglePlane →L[ℝ] SpaceTimeModel => L v) first
    have e₁ : (mfderiv I STModel (B.write∘T) y v : SpaceTimeModel) = leg (T y) (mfderiv I I T y v) :=
      mfderiv_comp_apply (I:=I) (I':=I) (I'':=STModel) y (bs'.mdifferentiableAt (by simp)) (ts.mdifferentiableAt (by simp)) v
    have ev : (mfderiv I I T y v : RealAnglePlane) = fderiv ℝ T y v := by rw [mfderiv_eq_fderiv]; rfl
    exact e₀.trans (e₁.trans (congrArg₂ leg ty ev))
  have point:A.write y=B.write (B.chart p):=(A.writeAt _ a).trans (co.self_of_nhds.trans (B.writeAt _ b).symm)
  refine ⟨f,g,?_⟩
  intro v z
  change H.g (A.write y) _ _=H.g (B.write (B.chart p)) _ _
  rw [jet v,jet z,point]

/-- Reverse the already paid true mixed foot transition using its actual
two-sided angular chart inverse, not positivity of an artificial screen. -/
theorem matchesAt_symm (A B:NativeMixedMetricRoom H E)(p:E)(a:p∈A.chart.source)(b:p∈B.chart.source)
    (h:A.MatchesAt B p):B.MatchesAt A p:=by
  let T:=A.chart.symm.trans B.chart;let ξ:=A.chart p;let η:=B.chart p
  have x:ξ∈T.source:=⟨A.chart.map_source a,by change A.chart.symm (A.chart p) ∈ B.chart.source;rw [A.chart.left_inv a];exact b⟩
  have tx:T ξ=η:=congrArg B.chart (A.chart.left_inv a)
  have y:η∈T.target:=tx ▸ T.map_source x
  have ty:T.symm η=ξ:=tx ▸ T.left_inv x
  obtain ⟨f,g,eq⟩:=h
  have invert(v:RealAnglePlane):fderiv ℝ T ξ (fderiv ℝ T.symm η v)=v:=by
    have germ:(T:RealAnglePlane→RealAnglePlane)∘T.symm=ᶠ[𝓝 η] id:=
      (T.open_target.eventually_mem y).mono fun u hu=>T.right_inv hu
    have fd: DifferentiableAt ℝ T (T.symm η):=ty.symm ▸ f.differentiableAt (by simp)
    have a':=germ.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp η fd (g.differentiableAt (by simp)),fderiv_id,ty] at a'
    exact congrArg (fun z:RealAnglePlane→L[ℝ]RealAnglePlane=>z v) a'
  refine ⟨g,f,?_⟩
  intro u v
  have e:=eq (fderiv ℝ T.symm η u) (fderiv ℝ T.symm η v)
  rw [invert u,invert v] at e
  exact e.symm

end NativeMixedMetricRoom
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.NativeMixedMetricRoom.same_anchor_germ_pays_true_metric_transition
#print axioms EMClassification.C30RSeatEnds.NativeMixedMetricRoom.matchesAt_symm
