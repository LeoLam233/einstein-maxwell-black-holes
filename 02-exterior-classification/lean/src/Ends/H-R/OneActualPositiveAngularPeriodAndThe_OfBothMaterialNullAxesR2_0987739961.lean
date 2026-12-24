import C30RSeatEndsTheSameBalancedAngularClockCarriesEveryFiniteSignedAxisToASmallTrueNormalRoomAndTransportsItsEntireOpenLocalInverseR4
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem the_signed_room_pulls_back_to_the_very_same_open_local_germ
    {X Y Z:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
    (i:X→Y)(openI:Topology.IsOpenEmbedding i)(F:Y→Z)(x:X)(physical:MaterialRoomAt F (i x)):
    MaterialRoomAt (F∘i) x:=by
  obtain ⟨G,gs,gr⟩:=physical
  obtain ⟨B,bs,read⟩:=openI.isLocalHomeomorph x
  refine ⟨B.trans G,⟨bs,?_⟩,?_⟩
  · change B x∈G.source
    rw [←read];exact gs
  · filter_upwards [(openI.continuous.tendsto x).eventually gr] with y hy
    change F (i y)=G (B y)
    simpa only [←read] using hy

private theorem a_physical_conjugacy_carries_the_existing_signed_inverse
    {X Z:Type*}[TopologicalSpace X][TopologicalSpace Z](D:X≃ₜX)(P:Z≃ₜZ)
    (F:X→Z)(carry:∀x,F (D x)=P (F x))(x:X)(known:MaterialRoomAt F x):
    MaterialRoomAt F (D x):=by
  obtain ⟨G,old,read⟩:=known
  have back:D.symm (D x)=x:=D.symm_apply_apply x
  have t:Tendsto D.symm (𝓝 (D x)) (𝓝 x):=by simpa only [back] using D.symm.continuous.tendsto (D x)
  refine ⟨D.symm.toOpenPartialHomeomorph.trans (G.trans P.toOpenPartialHomeomorph),?_,?_⟩
  · refine ⟨mem_univ _,?_,mem_univ _⟩
    change D.symm (D x)∈G.source
    rw [back];exact old
  · filter_upwards [t.eventually read] with y hy
    have eq:=carry (D.symm y);rw [D.apply_symm_apply] at eq
    exact eq.trans (congrArg P hy)

private theorem one_step_of_true_axial_contraction_recovers_every_finite_amplitude
    (a:ℝ)(ap:0≤a)(lt:a<1)(Q:ℝ→Prop)(near:∀ᶠ t in 𝓝 (0:ℝ),Q t)(step:∀t,Q (a*t)↔Q t)(v:ℝ):Q v:=by
  have t:Tendsto (fun n:ℕ=>a^n*v) atTop (𝓝 0):=by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ap lt).mul (tendsto_const_nhds (x:=v))
  obtain ⟨n,hit⟩:=(t.eventually near).exists
  have steps(k:ℕ):Q (a^k*v)↔Q v:=by
    induction k with
    | zero => simp only [pow_zero,one_mul]
    | succ k ih => rw [pow_succ',mul_assoc,step];exact ih
  exact (steps n).mp hit

/-- No invariant compact angular extension or artificial complete
angular family is assumed. The single old period fixes the labels
already on this actual open family. Signed inputs and their true
four-dimensional inverse survive up to every finite point of either
whole axis. The two axes need opposite directions of the same return. -/
theorem a_single_true_reciprocal_return_on_the_original_open_angular_marks_and_their_genuine_central_inverse_give_the_full_signed_room_at_all_finite_amplitudes_of_both_axes
    {C X Z:Type*}[TopologicalSpace C][TopologicalSpace X][TopologicalSpace Z]
    (i:C→X)(oi:Topology.IsOpenEmbedding i)(F:ℝ×ℝ×X→Z)(P:Z≃ₜZ)(a:ℝ)(gt:1<a)
    (actual:∀x y:ℝ,∀m:C,F (a*x,a⁻¹*y,i m)=P (F (x,y,i m)))
    (center:∀m:C,MaterialRoomAt F (0,0,i m)):
    ∀u v:ℝ,u*v=0→∀m:C,MaterialRoomAt (fun z:ℝ×ℝ×C=>F (z.1,z.2.1,i z.2.2)) (u,v,m):=by
  let V:=ℝ×ℝ×C
  let ip:=fun z:V=>(z.1,z.2.1,i z.2.2)
  let f:=F∘ip
  have ie:Topology.IsOpenEmbedding ip:=Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap oi)
  have ap:0<a:=zero_lt_one.trans gt
  let D:V≃ₜV:=
    { toFun:=fun z=>(a*z.1,a⁻¹*z.2.1,z.2.2)
      invFun:=fun z=>(a⁻¹*z.1,a*z.2.1,z.2.2)
      left_inv:=by rintro ⟨x,y,m⟩;simp only [←mul_assoc,inv_mul_cancel₀ ap.ne',mul_inv_cancel₀ ap.ne',one_mul]
      right_inv:=by rintro ⟨x,y,m⟩;simp only [←mul_assoc,inv_mul_cancel₀ ap.ne',mul_inv_cancel₀ ap.ne',one_mul]
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  have forward:∀x:V,f (D x)=P (f x):=fun x=>actual x.1 x.2.1 x.2.2
  have backward(x:V):f (D.symm x)=P.symm (f x):=by
    apply P.injective
    rw [P.apply_symm_apply,←forward,D.apply_symm_apply]
  have step(x:V):MaterialRoomAt f (D x)↔MaterialRoomAt f x:=by
    constructor
    · intro h;simpa only [D.symm_apply_apply] using a_physical_conjugacy_carries_the_existing_signed_inverse D.symm P.symm f backward (D x) h
    · exact a_physical_conjugacy_carries_the_existing_signed_inverse D P f forward x
  have shrink: a⁻¹<1:=inv_lt_one_of_one_lt₀ gt
  intro u v uv m
  have c:MaterialRoomAt f (0,0,m):=the_signed_room_pulls_back_to_the_very_same_open_local_germ ip ie F (0,0,m) (center m)
  obtain ⟨G,inside,read⟩:=c
  have near:∀ᶠ z:V in 𝓝 (0,0,m),MaterialRoomAt f z:=by
    filter_upwards [G.open_source.mem_nhds inside,eventually_eventually_nhds.mpr read] with z old germ
    exact ⟨G,old,germ⟩
  rcases mul_eq_zero.mp uv with h|h
  · subst u
    let embed:=fun s:ℝ=>((0:ℝ),s,m)
    have t:Tendsto embed (𝓝 0) (𝓝 (0,0,m)):=tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    apply one_step_of_true_axial_contraction_recovers_every_finite_amplitude a⁻¹ (inv_nonneg.mpr ap.le) shrink (fun s=>MaterialRoomAt f (0,s,m)) (t.eventually near) _ v
    intro s
    have eq:D (0,s,m)=(0,a⁻¹*s,m):=by change (a*0,_,_)=(0,_,_);rw [mul_zero]
    rw [←eq];exact step _
  · subst v
    let embed:=fun s:ℝ=>(s,(0:ℝ),m)
    have t:Tendsto embed (𝓝 0) (𝓝 (0,0,m)):=tendsto_id.prodMk_nhds tendsto_const_nhds
    apply one_step_of_true_axial_contraction_recovers_every_finite_amplitude a⁻¹ (inv_nonneg.mpr ap.le) shrink (fun s=>MaterialRoomAt f (s,0,m)) (t.eventually near) _ u
    intro s
    have eq:D (a⁻¹*s,0,m)=(s,0,m):=by change (a*(a⁻¹*s),a⁻¹*0,_)=(s,0,_);rw [←mul_assoc,mul_inv_cancel₀ ap.ne',one_mul,mul_zero]
    simpa only [eq] using (step (a⁻¹*s,0,m)).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_single_true_reciprocal_return_on_the_original_open_angular_marks_and_their_genuine_central_inverse_give_the_full_signed_room_at_all_finite_amplitudes_of_both_axes
