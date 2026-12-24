import C30RSeatEndsTheTrueZeroClockGermsAndTheirFutureTimeColumnOnTheCompactAngleOfOneMaterialTubePayEveryPositiveRadiusAndEveryOriginalTimeInOneUniformStripR3
import C30RSeatEndsThePhysicalTimeColumnOnOneConnectedOriginalAngularBodyKeepsItsFutureSignFromASingleActualMarkedPointThroughEveryTrueTimelikeWriterR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Θ" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Θ C][IsManifold 𝓘(ℝ,Θ) ∞ C]

theorem the_original_regular_zero_time_tube_with_its_actual_timelike_rays_and_one_future_material_mark_has_the_original_future_conormal_orientation_everywhere_in_its_entire_stationary_strip
 (H:ClassificationInput (M:=M) (S:=S))[CompactSpace C](P:StationaryFlow C)
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,Θ)) 𝓘(ℝ,Θ) ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (J:ℝ×(ℝ×C)→M)(a:ℝ)(ap:0<a)
 (act:∀u∈Ioo (0:ℝ) a,∀s (w:ℝ×C),J (u,w.1+s,P.eval s w.2)=H.flow.eval s (J (u,w)))
 (pc:IsPreconnected (univ:Set C))(y₀:C)
 (zero:∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→
  let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ));let w:=(z.1,(0:ℝ),z.2)
  ∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w))
 (neg:∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let f:=fun t:ℝ=>J (z.1,t,z.2);H.g (f 0) (velocity f 0) (velocity f 0)<0)
 (anchor:∀ᶠ z:ℝ×C in 𝓝 (0,y₀),0<z.1→let f:=fun t:ℝ=>J (z.1,t,z.2);FutureTimelike H.g H.timeDirection (f 0) (velocity f 0)):

 ∃d>0,d≤a ∧ ∀u∈Ioo (0:ℝ) d,∀(t:ℝ)(y:C),
  let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ));let w:=(u,t,y);let c:=fun s:ℝ=>J (u,s,y)
  (∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w)) ∧
   FutureCausal H.g H.timeDirection (c t) (velocity c t):=by
 classical
 let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ))
 let reg:=fun (r:ℝ)(y:C)=>let w:=(r,(0:ℝ),y)
     ∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w)
 let ray:=fun (r:ℝ)(y:C)(t:ℝ)=>J (r,t,y)
 let good:Set (ℝ×C):={z|0<z.1→ reg z.1 z.2 ∧
     H.g (ray z.1 z.2 0) (velocity (ray z.1 z.2) 0) (velocity (ray z.1 z.2) 0)<0}
 have edge:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior good:=by
   rintro ⟨r,y⟩ ⟨(rfl:r=0),_⟩
   apply mem_interior_iff_mem_nhds.mpr
   filter_upwards [zero y,neg y] with z q f
   exact fun hp=>⟨q hp,f hp⟩
 obtain ⟨O,Z,oo,_,src,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior edge
 have neighborhood:O∈𝓝 (0:ℝ):=oo.mem_nhds (src (mem_singleton (0:ℝ)))
 have fixed:Tendsto (fun r:ℝ=>(r,y₀)) (𝓝 0) (𝓝 (0,y₀)):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
 have one:=fixed.eventually anchor
 apply the_open_zero_time_material_germs_and_their_true_future_clock_give_one_common_strip_of_smooth_physical_inverses_and_the_real_future_velocity_at_all_stationary_times H P ps J a ap act
 intro y
 filter_upwards [continuous_fst.continuousAt.tendsto.eventually neighborhood,continuous_fst.continuousAt.tendsto.eventually one] with z hz han
 intro pos
 have full(x:C):reg z.1 x ∧ H.g (ray z.1 x 0) (velocity (ray z.1 x) 0) (velocity (ray z.1 x) 0)<0:=
    (show (z.1,x)∈good from interior_subset (box ⟨hz,all (mem_univ x)⟩)) pos
 have cut(x:C):ContMDiffAt (RModel.prod 𝓘(ℝ,Θ)) STModel ∞ (fun u:ℝ×C=>J (z.1,u)) (0,x):=by
   obtain ⟨_,_,_,js,_⟩:=(full x).1
   exact js.comp (0,x) (contMDiffAt_const.prodMk contMDiffAt_id)
 have future:FutureTimelike H.g H.timeDirection (ray z.1 z.2 0) (velocity (ray z.1 z.2) 0):=
    the_actual_timelike_velocity_of_a_smooth_physical_material_clock_has_the_future_sign_over_the_entire_same_connected_original_angular_body_if_it_does_at_one_real_angle H (fun u:ℝ×C=>J (z.1,u)) pc cut (fun x=>(full x).2) y₀ (han pos) z.2
 exact ⟨(full z.2).1,future.1.le,future.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_regular_zero_time_tube_with_its_actual_timelike_rays_and_one_future_material_mark_has_the_original_future_conormal_orientation_everywhere_in_its_entire_stationary_strip
