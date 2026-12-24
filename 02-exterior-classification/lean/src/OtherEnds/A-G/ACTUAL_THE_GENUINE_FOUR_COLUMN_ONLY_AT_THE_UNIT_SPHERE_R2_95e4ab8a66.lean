import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_WRITTEN_JACOBIAN_INJECTIVE
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E F:Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- In the actual open parameter chart the only continuity used is at the
center paired with its compact unit sphere. Values elsewhere in the total
chart are immaterial. A positive lower bound and a finite upper bound are
paid at the same time and tell us what room can be propagated. -/
theorem horizon_actual_own_frame_jet_has_a_uniform_upper_and_lower_sphere_margin_in_its_open_parameter_room
    (J:X→E→L[ℝ]F) (x:X) (L:E≃L[ℝ]F) (h₀:∀ v:E,J x v=L v)
    (hJ:∀ v:E,‖v‖=1 → ContinuousAt (fun q:X×E => J q.1 q.2) (x,v)) :
    ∃ δ a B:ℝ,0<δ ∧ 0<a ∧ 0<B ∧ ∀ y:X,‖y-x‖<δ → ∀ v:E,‖v‖=1 →
      a≤‖J y v‖ ∧ ‖J y v‖≤B := by
  let S:=sphere (0:E) 1
  let _ : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let d:=‖L.symm.toContinuousLinearMap‖+1
  let B:=‖L.toContinuousLinearMap‖+1
  let a:=1/d
  have hd:0<d:=add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have ha:0<a:=div_pos zero_lt_one hd
  have hB:0<B:=add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let f:=fun q:X×S => ‖J (x+q.1) q.2.val‖
  let U:Set (X×S):={q | a/2<f q ∧ f q<B}
  have hAxis (v:S):((0:X),v)∈interior U:=by
    have hv:‖v.val‖=1:=by simpa only [S,mem_sphere,dist_zero_right] using v.property
    have hMap:Continuous (fun q:X×S => (x+q.1,q.2.val)) :=
      (continuous_const.add continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hCont:ContinuousAt f (0,v):=by
      have hc:ContinuousAt (fun q:X×E => J q.1 q.2) (x+0,v.val):=by simpa only [add_zero] using hJ v.val hv
      exact ContinuousAt.comp (g:=fun q:X×E => ‖J q.1 q.2‖) (f:=fun q:X×S => (x+q.1,q.2.val)) hc.norm (hMap.continuousAt (x:=(0,v)))
    have hzero:f (0,v)=‖L v.val‖:=by change ‖J (x+0) v.val‖=_;rw [add_zero,h₀]
    have hin:1≤‖L.symm.toContinuousLinearMap‖*‖L v.val‖:=by
      have hh:=L.symm.toContinuousLinearMap.le_opNorm (L v.val)
      change ‖L.symm (L v.val)‖≤_ at hh
      rwa [L.symm_apply_apply,hv] at hh
    have hlow:a≤‖L v.val‖:=(div_le_iff₀ hd).mpr (by
      dsimp only [d]
      rw [mul_add,mul_one,mul_comm ‖L v.val‖ ‖L.symm.toContinuousLinearMap‖]
      linarith [norm_nonneg (L v.val)])
    have hup:‖L v.val‖≤‖L.toContinuousLinearMap‖:=by
      have hh:=L.toContinuousLinearMap.le_opNorm v.val
      change ‖L v.val‖≤‖L.toContinuousLinearMap‖*‖v.val‖ at hh
      simpa only [hv,mul_one] using hh
    have hh1:a/2<f (0,v):=hzero.symm ▸ (half_lt_self ha).trans_le hlow
    have hh2:f (0,v)<B:=hzero.symm ▸ (lt_add_of_le_of_pos hup zero_lt_one)
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hCont.eventually (Ioi_mem_nhds hh1)) (hCont.eventually (Iio_mem_nhds hh2)))
  obtain ⟨δ,hδ,hAll⟩:=horizon_generator_compact_frame_common_open_radius (interior U) isOpen_interior hAxis
  refine ⟨δ,a/2,B,hδ,half_pos ha,hB,?_⟩
  intro y hy v hv
  let w:S:=⟨v,by simpa only [S,mem_sphere,dist_zero_right] using hv⟩
  have hSmall:(y-x,w)∈U:=interior_subset (hAll (y-x) hy w)
  have hh:a/2<‖J (x+(y-x)) v‖ ∧ ‖J (x+(y-x)) v‖<B:=hSmall
  have he:x+(y-x)=y:=by abel
  rw [he] at hh
  exact ⟨hh.1.le,hh.2.le⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_own_frame_jet_has_a_uniform_upper_and_lower_sphere_margin_in_its_open_parameter_room
