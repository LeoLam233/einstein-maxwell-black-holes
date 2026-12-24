import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem one_actual_native_bilinear_screen_remains_positive_on_every_nonzero_direction_in_a_fixed_angular_room_when_its_central_form_is_spacelike
    {X E:Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (G:X→E→L[ℝ]E→L[ℝ]ℝ)
    (reg:∀v:E,‖v‖=1→ContinuousAt (fun z:X×E=>G z.1 z.2 z.2) (0,v))
    (positive:∀v:E,v≠0→0<G 0 v v):
    ∃r>0,∀y:X,‖y‖<r→∀v:E,v≠0→0<G y v v:=by
  let S:=sphere (0:E) 1
  let _ : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f:=fun z:X×S=>G z.1 z.2.val z.2.val
  let O:Set (X×S):={z|0<f z}
  have axis(w:S):((0:X),w)∈interior O:=by
    have unit:‖w.val‖=1:=by simpa only [S,mem_sphere,dist_zero_right] using w.property
    have nz:w.val≠0:=by intro eq;rw [eq,norm_zero] at unit;norm_num at unit
    have lower:0<f (0,w):=positive _ nz
    have cv:Continuous (fun z:X×S=>(z.1,z.2.val)):=continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    let C:=fun z:X×S=>(z.1,z.2.val)
    let g:=fun z:X×E=>G z.1 z.2 z.2
    have d:ContinuousAt g (C (0,w)):=reg w.val unit
    have fc:ContinuousAt f (0,w):=by
      change ContinuousAt (g ∘ C) (0,w)
      exact d.comp (show ContinuousAt C (0,w) from cv.continuousAt)
    exact mem_interior_iff_mem_nhds.mpr (fc.eventually (Ioi_mem_nhds lower))
  obtain ⟨r,rp,room⟩:=horizon_generator_compact_frame_common_open_radius (interior O) isOpen_interior axis
  refine ⟨r,rp,?_⟩
  intro y hy v nz
  have h0:0<‖v‖:=norm_pos_iff.mpr nz
  have hi:0<‖v‖⁻¹:=inv_pos.mpr h0
  let w:=‖v‖⁻¹ • v
  have normw:‖w‖=1:=by rw [show ‖w‖=|‖v‖⁻¹| * ‖v‖ by rw [show w=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs],abs_of_pos hi,inv_mul_cancel₀ h0.ne']
  let s:S:=⟨w,by simpa only [S,mem_sphere,dist_zero_right] using normw⟩
  have mem:(y,s)∈O:=interior_subset (s:=O) (room y hy s)
  have q:0<G y w w:=mem
  have k:0<‖v‖⁻¹*(‖v‖⁻¹*G y v v):=by simpa only [w,map_smul,smul_apply,smul_eq_mul] using q
  exact (mul_pos_iff_of_pos_left hi).mp ((mul_pos_iff_of_pos_left hi).mp k)
end
end EMClassification
#print axioms EMClassification.one_actual_native_bilinear_screen_remains_positive_on_every_nonzero_direction_in_a_fixed_angular_room_when_its_central_form_is_spacelike
