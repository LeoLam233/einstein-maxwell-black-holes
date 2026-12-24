import C30RSeatEndsSmoothFullMaterialFlight
import C30RSeatEndsTrueFlightHasSmoothOpenInverse
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Both directions of the *same* physical Gaussian material exponential
are smooth throughout one signed, open, spatially extended coordinate room.
In this actual four-dimensional room the radial row is exactly dt, all
inverse derivatives are genuine, and the r>0 original reference points
are included alongside their boundary. -/
theorem each_native_material_angle_and_physical_time_level_has_one_true_two_sided_smooth_open_signed_exponential_chart_with_its_exact_radial_metric_row_on_every_point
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
    ∃(G:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel)(O:Set (ℝ×E)),
       IsOpen O ∧ (0,x)∈O ∧ O⊆G.source ∧ EqOn F G O ∧
       ∀z∈O,H.actualExpBase (b z.2,z.1 • N' z.2)∈j.source ∧
         ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (fun w:ℝ×E=>H.actualExpBase (b w.2,w.1 • N' w.2)) z ∧
         ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ G.symm (F z) ∧
         (∃B:(ℝ×E)≃L[ℝ]SpaceTimeModel,HasFDerivAt F (B:(ℝ×E)→L[ℝ]SpaceTimeModel) z) ∧
         ∀v:ℝ×E,immersionMetric (coordTensor H.g p) F z v (1,0)=v.2.1:=by
  intro E I A L e Z b x p j D N' F smooth rank metric pos direction normal
  let ua:Set E:=Prod.snd ⁻¹' e.target
  have op:IsOpen ua:=e.open_target.preimage continuous_snd
  have yu:x∈ua:=e.map_source (mem_chart_source _ _)
  have own:=writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room H V y γ N smooth rank metric pos direction normal
  obtain ⟨ns,⟨G,gs,gt,geq,back,gsm,_,_⟩,a,ap,U,uo,xu,rad⟩:=
    original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential H V γ N t y smooth rank metric pos direction normal
  have data:∀ᶠ z in 𝓝 x,ContMDiffAt L STModel ∞ b z ∧ ContDiffAt ℝ ∞ (fun z:E=>chartForward p (b z) (N' z)) z:=by
    filter_upwards [op.mem_nhds yu,ns] with z uz nh;exact ⟨(own z uz).1,nh⟩
  obtain ⟨U',uo',ux',_,forward,native⟩:=
    the_same_true_smooth_physical_exponential_of_the_material_screen_is_smooth_on_one_open_joint_signed_radial_and_label_room H b N' x p (mem_extChartAt_source p) data
  have s:∀ᶠ z in 𝓝 ((0:ℝ),x),ContDiffAt ℝ ∞ F z:=by
    filter_upwards [uo'.mem_nhds ux'] with z hz;exact forward.contDiffAt (uo'.mem_nhds hz)
  have fj:F (0,x)=j p:=by
    change j (H.actualExpBase (b x,(0:ℝ) • N' x))=j (b x)
    rw [zero_smul]
    exact congrArg j (congrArg Prod.fst (H.actualExpPhase_zero_launch (b x)))
  have center:G (0,x)=j p:=geq.self_of_nhds.trans fj
  have C:ContDiffAt ℝ ∞ G.symm (G (0,x)):=center.symm ▸ gsm
  obtain ⟨W,wo,wx,ws,we,wb⟩:=
    a_truly_smooth_physical_flight_on_one_open_room_and_its_actual_zero_inverse_jet_give_a_single_two_sided_smooth_room_with_its_nonsingular_derivative_at_every_point F G (0,x) gs geq.symm s C
  let O:=W∩U'∩(Ioo (-a) a ×ˢ U)
  have oo:IsOpen O:=(wo.inter uo').inter (isOpen_Ioo.prod uo)
  refine ⟨G,O,oo,⟨⟨wx,ux'⟩,⟨neg_lt_zero.mpr ap,ap⟩,xu⟩,fun _ h=>ws h.1.1,fun _ h=>we h.1.1,?_⟩
  intro z hz
  have d:=wb z hz.1.1
  exact ⟨(rad z hz.2).1,native z hz.1.2,d.1,d.2.1,d.2.2,(rad z hz.2).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_native_material_angle_and_physical_time_level_has_one_true_two_sided_smooth_open_signed_exponential_chart_with_its_exact_radial_metric_row_on_every_point
