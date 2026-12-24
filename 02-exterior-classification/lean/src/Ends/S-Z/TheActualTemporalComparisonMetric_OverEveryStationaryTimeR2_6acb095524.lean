import C30RSeatEndsTheActualStationaryParameterRatioAndAngularMetricTogetherWithTheTwoTrueBarrierSlopesHaveOneCompactAdmissibleSpacetimeFirstJetChamberIndependentlyOfActualTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel


/-- The unperturbed slice has its genuine inverse temporal covector; compactness
then pays the entire common open slope aperture.  One need not bound t. -/
theorem every_actual_parameter_dependent_temporal_metric_and_a_true_smooth_signed_radial_slope_vanishing_at_zero_have_one_compact_admissible_barrier_jet_body_uniform_in_all_stationary_time
 {P X:Type*}[NormedAddCommGroup P][NormedSpace ℝ P][NormedAddCommGroup X][NormedSpace ℝ X]
 (S:Set P)(K:Set X)(sc:IsCompact S)(kc:IsCompact K)(π:E→L[ℝ]X)(G:P×X→Matrix Ix4 Ix4 ℝ)(q:ℝ×X→Ix3→ℝ)
 (gs:∀s∈S,∀x∈K,ContDiffAt ℝ ∞ G (s,x))
 (safe:∀s∈S,∀x∈K,(G (s,x)).det<0 ∧ ((G (s,x))⁻¹) 0 0<0)
 (qs:∀a:ℝ,∀x∈K,ContDiffAt ℝ ∞ q (a,x))(zero:∀x∈K,q (0,x)=0):
 ∃d>0,∃J:Set C30RTod5BarrierFirstJet,IsCompact J ∧ J⊆c30rTod5BarrierFirstJetDomain ∧
 ∀s∈S,∀a∈Icc (-d) d,∀z:E,π z∈K→∀ (g:Cov2)(v:GraphSlopeField),
 (fun w:E=>(g w,v w))=ᶠ[𝓝 z](fun w=>(G (s,π w),q (a,π w)))→c30rTod5NativeBarrierFirstJetOf g v z∈J:=by
 let slot:=fun w:(ℝ×P)×X=>(G (w.1.2,w.2),q (w.1.1,w.2))
 let C₀:=(({0}:Set ℝ)×ˢS)×ˢK
 have cc:IsCompact C₀:=(isCompact_singleton.prod sc).prod kc
 have ws (a:ℝ)(s:P)(hs:s∈S)(x:X)(hx:x∈K):ContDiffAt ℝ ∞ slot ((a,s),x):=by
   have u:ContDiffAt ℝ ∞ (fun w:(ℝ×P)×X=>(w.1.2,w.2)) ((a,s),x):=by fun_prop
   have v:ContDiffAt ℝ ∞ (fun w:(ℝ×P)×X=>(w.1.1,w.2)) ((a,s),x):=by fun_prop
   exact ((gs s hs x hx).comp (f := fun w : (ℝ×P)×X => (w.1.2,w.2)) ((a,s),x) u).prodMk ((qs a x hx).comp (f := fun w : (ℝ×P)×X => (w.1.1,w.2)) ((a,s),x) v)
 let O:=slot ⁻¹' c30rTod5BarrierSlotDomain
 have live:C₀⊆interior O:=by
   rintro ⟨⟨a,s⟩,x⟩ ⟨⟨aa,hs⟩,hx⟩
   have az:a=0:=aa
   subst a
   have ok:slot ((0,s),x)∈c30rTod5BarrierSlotDomain:=by
     refine ⟨(safe _ hs _ hx).1,?_⟩
     change 0<c30rTod5BarrierSlotPressure (G (s,x),q (0,x))
     rw [zero _ hx]
     simpa [c30rTod5BarrierSlotPressure,stationaryGraphPressure] using (neg_pos.mpr (safe s hs x hx).2)
   exact mem_interior_iff_mem_nhds.mpr ((ws 0 s hs x hx).continuousAt.preimage_mem_nhds
     (c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain.1.mem_nhds ok))
 obtain ⟨d,dp,tube⟩:=cc.exists_cthickening_subset_open isOpen_interior live
 let C₁:=(Icc (-d) d×ˢS)×ˢK
 have cin:C₁⊆O:=by
   rintro ⟨⟨a,s⟩,x⟩ ⟨⟨ha,hs⟩,hx⟩
   apply interior_subset (tube _)
   apply Metric.mem_cthickening_of_dist_le _ ((0,s),x) d C₀ ⟨⟨rfl,hs⟩,hx⟩
   simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg,abs_nonneg] using (abs_le.mpr ha)
 obtain ⟨J,cj,sj,all⟩:=every_genuine_stationary_model_slot_and_the_two_actual_graph_slope_jets_range_in_one_compact_admissible_chamber_over_the_same_physical_ratio_and_angle_body
   C₁ ((isCompact_Icc.prod sc).prod kc) π slot (fun w hw=>ws _ _ hw.1.2 _ hw.2) cin
 exact ⟨d,dp,J,cj,sj,fun s hs a ha z hz g v germ=>all (a,s) z ⟨⟨ha,hs⟩,hz⟩ g v germ⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_parameter_dependent_temporal_metric_and_a_true_smooth_signed_radial_slope_vanishing_at_zero_have_one_compact_admissible_barrier_jet_body_uniform_in_all_stationary_time
