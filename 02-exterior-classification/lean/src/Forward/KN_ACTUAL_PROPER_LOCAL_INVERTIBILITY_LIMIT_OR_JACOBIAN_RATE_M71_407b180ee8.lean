import TOD2_FORWARD_KN_ACTUAL_LIFTING_THE_REAL_SPHERICAL_LEVEL_ONCE_AND_THE_RADIAL_HOMOTOPY_MAKES_EVERY_CONNECTED_COVERING_OF_THE_ENTIRE_ROUND_TARGET_TRIVIAL_WITHOUT_AN_ADM_FIBER_SEED_M69

namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

theorem kn_actual_the_true_complete_round_radial_strips_and_connected_original_section_force_global_univalence_without_any_marked_far_fiber_or_second_derivative_bound
    {B:Type*} [TopologicalSpace B] [T2Space B] [PreconnectedSpace B] (b:B)
    (Y:B→SpaceModel) (loc:IsLocalHomeomorph Y) (c:SpaceModel) (d:ℝ) (dn:0≤d)
    (inside:∀x,d<dist (Y x) c) (strip:∀a k:ℝ,d<a→IsCompact {x:B|dist (Y x) c∈Icc a k}) :
    ∃e:B≃ₜactualRecoveryRadialExterior c d,∀x,(e x).val=Y x:=by
  let Z:=actualRecoveryRadialExterior c d
  let f:B→Z:=actualRecoveryRoundExteriorRead Y c d inside
  have lf:IsLocalHomeomorph ((Subtype.val:Z→SpaceModel)∘f):=loc
  have locZ:IsLocalHomeomorph f:=lf.of_comp
    (actual_recovery_radial_exterior_open c d).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (loc.continuous.subtype_mk _)
  have pr:IsProperMap f:=actual_round_exterior_compact_from_same_radial_strips Y loc.continuous c d inside strip
  have cov:IsCoveringMap f:=fun z=>proper_actual_fiber_evenly_covered pr locZ z
  let r:=fun z:Z=>dist z.val c
  have rc:Continuous r:=continuous_subtype_val.dist continuous_const
  have rad (z:Z):d<r z:=z.prop
  have rp (z:Z):0<r z:=dn.trans_lt (rad z)
  let v:=fun z:Z=>(r z)⁻¹ • (z.val-c)
  have vc:Continuous v:=(rc.inv₀ (fun z=>(rp z).ne')).smul (continuous_subtype_val.sub continuous_const)
  have vu (z:Z):‖v z‖=1:=by
    change ‖(r z)⁻¹ • (z.val-c)‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (rp z).le)]
    exact inv_mul_cancel₀ (rp z).ne'
  let n:=fun z:Z=>(⟨v z,by rw [Metric.mem_sphere,dist_zero_right,vu]⟩:ActualEndUnitSphere)
  have nc:Continuous n:=vc.subtype_mk _
  let point:=fun (t:ℝ) (v:ActualEndUnitSphere)=>c+t • v.val
  have pd (t:ℝ) (dt:d<t) (v:ActualEndUnitSphere):d<dist (point t v) c:=by
    change d<dist (actualMPGreenSpherePoint c t v) c
    rw [actual_MP_sphere_ray_dist,abs_of_pos (dn.trans_lt dt)]
    exact dt
  have ident (z:Z):point (r z) (n z)=z.val:=by
    change c+r z • ((r z)⁻¹ • (z.val-c))=z.val
    rw [smul_smul,mul_inv_cancel₀ (rp z).ne',one_smul]
    abel
  let a:=r (f b)
  have ha:d<a:=rad _
  let i:=fun v:ActualEndUnitSphere=>(⟨point a v,pd a ha v⟩:Z)
  have ic₀:Continuous (fun v:ActualEndUnitSphere=>c+a • v.val):=by
    have cv:Continuous (fun v:ActualEndUnitSphere=>(v.val:SpaceModel)):=continuous_subtype_val
    have ca:Continuous (fun _:ActualEndUnitSphere=>a):=continuous_const
    have cc:Continuous (fun _:ActualEndUnitSphere=>c):=continuous_const
    exact cc.add (ca.smul cv)
  have ic:Continuous i:=ic₀.subtype_mk _
  have onSphere:f b=i (n (f b)):=Subtype.ext (ident (f b)).symm
  let k:=fun (w:unitInterval×Z)=>(1-(w.1:ℝ))*a+w.1*r w.2
  have kc:Continuous k:=((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul (rc.comp continuous_snd))
  have dk (w:unitInterval×Z):d<k w:=by
    rcases w with ⟨t,z⟩
    have conv:((1-(t:ℝ))*a+(t:ℝ)*r z)∈Ioi d:=(convex_Ioi d) ha (rad z)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    exact conv
  let H:C(unitInterval×Z,Z):=⟨fun w=>⟨point (k w) (n w.2),pd _ (dk w) _⟩,
    (continuous_const.add (kc.smul (vc.comp continuous_snd))).subtype_mk _⟩
  have first (z:Z):H (0,z)=i (n z):=by
    apply Subtype.ext
    change point ((1-(0:ℝ))*a+0*r z) (n z)=point a (n z)
    rw [sub_zero,one_mul,zero_mul,add_zero]
  have last (z:Z):H (1,z)=z:=by
    apply Subtype.ext
    change point ((1-(1:ℝ))*a+1*r z) (n z)=z.val
    rw [sub_self,zero_mul,one_mul,zero_add,ident]
  obtain ⟨e,read⟩:=kn_actual_a_single_true_sphere_lift_and_the_radial_continuation_produce_a_global_two_sided_inverse_in_the_connected_cover f cov i ic (n (f b)) b onSphere n nc H first last
  exact ⟨e,fun x=>congrArg Subtype.val (read x)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_complete_round_radial_strips_and_connected_original_section_force_global_univalence_without_any_marked_far_fiber_or_second_derivative_bound
