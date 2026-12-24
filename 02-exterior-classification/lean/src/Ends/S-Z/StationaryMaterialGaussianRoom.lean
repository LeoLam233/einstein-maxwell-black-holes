import C30RSeatEndsMaterialChartSpacetimeColumns
import C30RSeatEndsActualClockExponentialRoom
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- True local Gaussian null coordinates on the material sheet in its own
actual smooth clock and native angle chart. They use the very same
outward normal as the physical stationary transport at *all* time levels.
The exact radial metric row is dt (including its zero radial and angular
entries), rather than an unspecified nonzero multiple. -/
theorem original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (N:(w:ℝ×C)→TVec (V w))(t:ℝ)(y:C):
    let E:=ℝ×(ℝ×ℝ);let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let L:=𝓘(ℝ,E)
    let e:=chartAt (ℝ×ℝ) y;let Z:=fun z:E=>(z.1,e.symm z.2);let b:=V∘Z
    let x: E:=(t,e y);let p:=b x;let j:=extChartAt STModel p
    let D:=fun w=>mfderiv A STModel V w;let N':=fun z:E=>N (Z z)
    let F:=fun z:ℝ×E=>j (H.actualExpBase (b z.2,z.1 • N' z.2))
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:E,H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀u v,v≠0→0<γ u v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧
      H.g (V w) (N w) (N w)=0)→
    (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ (fun a:E=>chartForward p (b a) (N' a)) z) ∧
    (∃J:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel,(0,x)∈J.source ∧ j p∈J.target ∧
      J=ᶠ[𝓝 (0,x)] F ∧ J.symm (j p)=(0,x) ∧ ContDiffAt ℝ ∞ J.symm (j p) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),x),J.symm (F z)=z) ∧ ∀ᶠ w in 𝓝 (j p),F (J.symm w)=w) ∧
    ∃ε>0,∃O:Set E,IsOpen O ∧ x∈O ∧ ∀z∈Ioo (-ε) ε ×ˢ O,
      H.actualExpBase (b z.2,z.1 • N' z.2)∈j.source ∧
      ∀v:ℝ×E,immersionMetric (coordTensor H.g p) F z v (1,0)=v.2.1:=by
  intro E I A L e Z b x p j D N' F smooth rank metric pos direction normal
  let K:=fun z=>mfderiv L STModel b z
  let n:=fun z:E=>H.originalHorizonPhysicalTransverse (b z) (K z (1,0)) (K z (0,(1,0))) (K z (0,(0,1))) (H.timeDirection (b z))
  let F₀:=fun z:ℝ×E=>j (H.actualExpBase (b z.2,z.1 • n z.2))
  let U:Set E:=Prod.snd ⁻¹' e.target
  have op:IsOpen U:=e.open_target.preimage continuous_snd
  have xu:x∈U:=e.map_source (mem_chart_source _ _)
  have own:=writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room H V y γ N smooth rank metric pos direction normal
  have eq(z:E)(hz:z∈U):n z=N' z:=(own z hz).2.2.2.2.2.1
  have data:∀ᶠ z in 𝓝 x,ContMDiffAt L STModel ∞ b z ∧ (∀v:E,H.g (b z) (K z (1,0)) (K z v)=0) ∧
      H.g (b z) (K z (1,0)) (H.timeDirection (b z))<0 ∧0<horizonScreenGramDet (H.g (b z)) (K z (0,(1,0))) (K z (0,(0,1))):=by
    filter_upwards [op.mem_nhds xu] with z hz
    have a:=own z hz;exact ⟨a.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1⟩
  obtain ⟨ns,⟨J,jx,jp,form,back,bs,lr,rl⟩,ε,ep,O,oo,ox,rr⟩:=
    the_true_material_clock_sheet_in_one_genuine_angle_chart_constructs_its_own_smooth_normal_actual_radial_exponential_and_open_four_dimensional_inverse_at_the_written_origin H b x p (mem_extChartAt_source _) data (own x xu).2.1
  have same(z:ℝ×E)(hz:z.2∈U):F₀ z=F z:=congrArg (fun v:SpaceTimeModel=>j (H.actualExpBase (b z.2,z.1 • v))) (eq z.2 hz)
  have germ(z:ℝ×E)(hz:z.2∈U):F₀=ᶠ[𝓝 z]F:=by filter_upwards [(op.preimage continuous_snd).mem_nhds hz] with w hw;exact same w hw
  have JF₀:J=ᶠ[𝓝 ((0:ℝ),x)] F₀:=Eventually.of_forall form
  have JF:J=ᶠ[𝓝 ((0:ℝ),x)] F:=JF₀.trans (germ (0,x) xu)
  refine ⟨?_,⟨J,jx,jp,JF,back,bs,?_,?_⟩,ε,ep,O∩U,oo.inter op,⟨ox,xu⟩,?_⟩
  · filter_upwards [ns,op.mem_nhds xu] with z g hz
    change ContDiffAt ℝ ∞ (fun w:E=>chartForward p (b w) (n w)) z at g
    apply g.congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hz] with w hw
    exact congrArg (chartForward p (b w)) (eq w hw).symm
  · filter_upwards [lr,germ (0,x) xu] with w h q
    exact (congrArg J.symm q).symm.trans h
  · have ret:J.symm (j p)=(0,x):=back
    have cv:Tendsto J.symm (𝓝 (j p)) (𝓝 ((0:ℝ),x)):=ret ▸ (J.symm.continuousAt jp).tendsto
    filter_upwards [rl,cv.eventually (germ (0,x) xu)] with w h v;exact v.symm.trans h
  · intro z hz
    have a:=rr z ⟨hz.1,hz.2.1⟩
    have near:=germ z hz.2.2
    have ev:H.actualExpBase (b z.2,z.1 • n z.2)=H.actualExpBase (b z.2,z.1 • N' z.2):=
      congrArg (fun u:SpaceTimeModel=>H.actualExpBase (b z.2,z.1 • u)) (eq z.2 hz.2.2)
    refine ⟨ev ▸ a.1,?_⟩
    intro v
    have eqr:immersionMetric (coordTensor H.g p) F₀ z v (1,0)=immersionMetric (coordTensor H.g p) F z v (1,0):=by
      unfold immersionMetric;rw [near.self_of_nhds,near.fderiv_eq]
    have m:=a.2.2 v
    have read: H.g (b z.2) (K z.2 v.2) (n z.2)=v.2.1:=
      (congrArg (fun u:SpaceTimeModel=>H.g (b z.2) (K z.2 v.2) u) (eq z.2 hz.2.2)).trans ((own z.2 hz.2.2).2.2.2.2.2.2 v.2)
    exact eqr.symm.trans (m.trans read)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential
