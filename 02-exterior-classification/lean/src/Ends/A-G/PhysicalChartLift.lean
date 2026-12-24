import C30RSeatEndsNativeReferenceProjection
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- An actual angle chart, an actual spacetime chart, and the genuine written
inverse return a local open inverse in the *original* spacetime. The
physically chosen map need agree with the written map only on their
common neighborhood. -/
theorem a_true_written_spacetime_inverse_in_one_original_angle_room_is_a_native_local_inverse_of_the_actual_material_tube
    {X E M F:Type*}[TopologicalSpace X][TopologicalSpace E][TopologicalSpace M][TopologicalSpace F]
    (J:X→M)(x:X)(A:OpenPartialHomeomorph X E)(B:OpenPartialHomeomorph M F)
    (G:OpenPartialHomeomorph E F)(ax:x∈A.source)(gx:A x∈G.source)
    (inB:∀ᶠ z in 𝓝 x,J z∈B.source)
    (coord:G=ᶠ[𝓝 (A x)] (fun u:E=>B (J (A.symm u)))):
    ∃N:OpenPartialHomeomorph X M,x∈N.source ∧ J=ᶠ[𝓝 x] N:=by
  have same:∀ᶠ z in 𝓝 x,G (A z)=B (J z):=by
    filter_upwards [(A.continuousAt ax).tendsto.eventually coord,A.open_source.mem_nhds ax] with z h sz
    exact h.trans (congrArg (fun a:X=>B (J a)) (A.left_inv sz))
  let K:=A.trans (G.trans B.symm)
  have bg:G (A x)∈B.target:=by rw [same.self_of_nhds];exact B.map_source inB.self_of_nhds
  have xK:x∈K.source:=⟨ax,gx,bg⟩
  refine ⟨K,xK,?_⟩
  filter_upwards [same,inB] with z h b
  change J z=B.symm (G (A z))
  rw [h,B.left_inv b]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_written_spacetime_inverse_in_one_original_angle_room_is_a_native_local_inverse_of_the_actual_material_tube
