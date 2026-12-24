import TOD2_FORWARD_KN_ACTUAL_THE_ENTIRE_ORIGINAL_UNSCALED_ROUND_SHELL_SELECTS_EXACTLY_ONE_INNER_LABEL_AND_THE_GLOBAL_LOGARITHMIC_SPHERICAL_PRODUCT_WITHOUT_MATCHING_ANY_FAR_CARTESIAN_FRAMES_M72
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem kn_actual_a_full_positive_radius_exterior_with_a_finite_original_end_exhaustion_and_escaping_outer_tail_has_at_least_one_original_inner_label_without_a_boundary_existence_assumption
    {B I:Type*} [TopologicalSpace B] (Y:B→SpaceModel) (c:SpaceModel) (r:ℝ) (rn:0≤r)
    (E:B≃ₜactualRecoveryRadialExterior c r) (read:∀x,(E x).val=Y x)
    (T:I→ℕ→Set B) (O:ℕ→Set B) (core:∀n,IsCompact ((⋃i,T i n)∪O n)ᶜ)
    (far:∀b:ℝ,∃n,∀x∈O n,b<dist (Y x) c):Nonempty I:=by
  classical
  have yc:Continuous Y:=(continuous_subtype_val.comp E.continuous).congr read
  have sub (x:B):r<dist (Y x) c:=by rw [←read x];exact (E x).property
  have onto (s:ℝ) (rs:r<s):∃x:B,dist (Y x) c=s:=by
    let n:GraphUnitSphere:=⟨endUnitAxis 0,by rw [mem_sphere,dist_zero_right,actual_recovery_end_axis_norm]⟩
    let y:=actualMPGreenSpherePoint c s n
    have lab:dist y c=s:=by change dist (actualMPGreenSpherePoint c s n) c=s;rw [actual_MP_sphere_ray_dist,abs_of_pos (rn.trans_lt rs)]
    let v:actualRecoveryRadialExterior c r:=⟨y,by change r<dist y c;rwa [lab]⟩
    refine ⟨E.symm v,?_⟩
    rw [←read,E.apply_symm_apply]
    exact lab
  by_contra no
  obtain ⟨n,high⟩:=far (r+1)
  have empty:(⋃i,T i n)=∅:=eq_empty_iff_forall_notMem.mpr (fun x h=>by obtain ⟨i,_⟩:=mem_iUnion.mp h;exact no ⟨i⟩)
  have compact:IsCompact (O n)ᶜ:=by simpa only [empty,empty_union] using core n
  obtain ⟨x,hx⟩:=onto (r+1/2) (by linarith)
  have xin:x∈(O n)ᶜ:=fun yes=>by have prev:=high x yes;linarith only [prev,hx]
  obtain ⟨z,_,min⟩:=compact.exists_isMinOn (f:=fun x:B=>dist (Y x) c) ⟨x,xin⟩ (yc.dist continuous_const).continuousOn
  let s:=(r+dist (Y z) c)/2
  have s0:r<s:=by dsimp only [s];linarith only [sub z]
  have sz:s<dist (Y z) c:=by dsimp only [s];linarith only [sub z]
  obtain ⟨x',hv⟩:=onto s s0
  have minx:dist (Y z) c≤dist (Y x) c:=min xin
  have near:x'∈(O n)ᶜ:=fun yes=>by have a:=high x' yes;linarith only [a,hv,sz,minx,hx]
  have low:dist (Y z) c≤dist (Y x') c:=min near
  linarith only [low,hv,sz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_full_positive_radius_exterior_with_a_finite_original_end_exhaustion_and_escaping_outer_tail_has_at_least_one_original_inner_label_without_a_boundary_existence_assumption
