import C30RSeatEndsStationaryMaterialGaussianRoom
open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- A smooth original written exponential on an open neighborhood and the
true inverse jet at its zero launch give genuine two-sided smoothness on
one open room. To avoid an invalid propagation of an infinite-order germ,
only propagate C¹ of the inverse at first; bootstrap on the entire room
using the actual forward map and its true inverse. -/
theorem a_truly_smooth_physical_flight_on_one_open_room_and_its_actual_zero_inverse_jet_give_a_single_two_sided_smooth_room_with_its_nonsingular_derivative_at_every_point
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℝ F][FiniteDimensional ℝ F]
    (f:E→F)(G:OpenPartialHomeomorph E F)(x:E)(start:x∈G.source)
    (eq:f=ᶠ[𝓝 x]G)(openFlight:∀ᶠ w in 𝓝 x,ContDiffAt ℝ ∞ f w)
    (back:ContDiffAt ℝ ∞ G.symm (G x)):
    ∃O:Set E,IsOpen O ∧ x∈O ∧ O⊆G.source ∧ EqOn f G O ∧
      ∀z∈O,ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ G.symm (f z) ∧
        ∃D:E≃L[ℝ]F,HasFDerivAt f (D:E→L[ℝ]F) z:=by
  have C1:ContDiffAt ℝ 1 G.symm (G x):=back.of_le (by simp)
  have near:∀ᶠ w in 𝓝 (G x),ContDiffAt ℝ 1 G.symm w:=C1.eventually (by simp)
  have both:∀ᶠ z in 𝓝 x,(f z=G z ∧ ContDiffAt ℝ ∞ f z) ∧ z∈G.source ∧ ContDiffAt ℝ 1 G.symm (G z):=by
    filter_upwards [eq,openFlight,G.open_source.mem_nhds start,(G.continuousAt start).tendsto.eventually near] with z e h m b
    exact ⟨⟨e,h⟩,m,b⟩
  obtain ⟨O,good,oo,ox⟩:=mem_nhds_iff.mp both
  refine ⟨O,oo,ox,fun _ h=>(good h).2.1,fun _ h=>(good h).1.1,?_⟩
  intro z hz
  obtain ⟨⟨same,sm⟩,src,inv⟩:=good hz
  have germ:f=ᶠ[𝓝 z]G:=by filter_upwards [oo.mem_nhds hz] with w hw;exact (good hw).1.1
  have gs:ContDiffAt ℝ ∞ G z:=sm.congr_of_eventuallyEq germ.symm
  let A:=fderiv ℝ G z;let B:=fderiv ℝ G.symm (G z)
  have gd:DifferentiableAt ℝ G z:=gs.differentiableAt (by simp)
  have id':DifferentiableAt ℝ G.symm (G z):=inv.differentiableAt (by simp)
  have left:G.symm∘G=ᶠ[𝓝 z]id:=by filter_upwards [G.open_source.mem_nhds src] with w hw;exact G.left_inv hw
  have right:G∘G.symm=ᶠ[𝓝 (G z)]id:=by filter_upwards [G.open_target.mem_nhds (G.map_source src)] with w hw;exact G.right_inv hw
  have eqₗ:=left.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z id' gd, fderiv_id] at eqₗ
  have eqᵣ:=right.fderiv_eq (𝕜:=ℝ)
  have GD:DifferentiableAt ℝ G (G.symm (G z)):=by rw [G.left_inv src];exact gd
  rw [fderiv_comp (G z) GD id',G.left_inv src,fderiv_id] at eqᵣ
  have l(v:E):B (A v)=v:=DFunLike.congr_fun eqₗ v
  have r(v:F):A (B v)=v:=DFunLike.congr_fun eqᵣ v
  have bij:Bijective A:=⟨fun u v h=>(l u).symm.trans ((congrArg B h).trans (l v)),fun v=>⟨B v,r v⟩⟩
  let D:E≃L[ℝ]F:=(LinearEquiv.ofBijective A.toLinearMap bij).toContinuousLinearEquiv
  have da:(D:E→L[ℝ]F)=A:=ContinuousLinearMap.ext (fun _=>rfl)
  have deriv:HasFDerivAt G (D:E→L[ℝ]F) z:=da.symm ▸ gd.hasFDerivAt
  have inv':ContDiffAt ℝ ∞ G.symm (G z):=G.contDiffAt_symm (G.map_source src) (by rwa [G.left_inv src]) (by rwa [G.left_inv src])
  exact ⟨sm,same.symm ▸ inv',D,deriv.congr_of_eventuallyEq germ⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_truly_smooth_physical_flight_on_one_open_room_and_its_actual_zero_inverse_jet_give_a_single_two_sided_smooth_room_with_its_nonsingular_derivative_at_every_point
