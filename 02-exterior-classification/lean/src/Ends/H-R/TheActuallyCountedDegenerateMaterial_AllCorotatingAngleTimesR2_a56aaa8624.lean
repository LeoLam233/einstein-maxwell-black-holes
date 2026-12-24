import C30RSeatEndsTheZeroTimeInverseOfThisSameCountedAngularComponentRealizesItsOriginalAngularInvariantRadialClockCorrectionAndRadiusAsActualScalarsOnTheEntireStationarySaturationR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- The time used for the final extremal model is the physical signed
v+Γ/r, on the very counted orbit and at every material angle. The co-rotating
statement is literal even if -log x is large and the two angles differ. -/
theorem the_same_physical_counted_degenerate_writer_realizes_its_final_positive_density_radius_and_its_exact_stationary_model_clock_on_the_entire_deep_angular_cylinder
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (t:ℝ)(tp:0<t)(ta:t<D.a)(target:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (read:∀a,-Real.log t<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
 (J:ℝ→ℝ×↥c.val→M)(base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
 (up:Bool)(ε:ℝ)(ep:0<ε)(flow:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
 (Γ:↥c.val→ℝ)(gp:∀y,0<Γ y)(gc:Continuous Γ)(invariant:∀s y,Γ (D.P.eval s y)=Γ y)
 (Φ:↥c.val×ℝ→↥c.val)(dens:∀s y,Γ (Φ (y,s))=Γ y):
 ∃ (τ X:M→ℝ)(w δ:ℝ),0<w ∧ 0<δ ∧
 (∀z∈H.outside,∀s:ℝ,τ (H.flow.eval s z)=s+τ z ∧ X (H.flow.eval s z)=X z) ∧
 (∀r∈Ioo (0:ℝ) w,∀s y,X (J r (s,y))=r/Γ y ∧ τ (J r (s,y))=orientedStationaryTime up (s+Γ y/r)) ∧
 ∀x∈Ioo (0:ℝ) δ,∀s:ℝ,∀θ:↥c.val,
 let y:=Φ (θ,-Real.log x);let p:=J (Γ y*x) (s-1/x,y)
 X p=x ∧ τ p=orientedStationaryTime up s ∧ Γ y=Γ θ:=by
 classical
 obtain ⟨v,w₀,w₀p,va,vr⟩:=the_zero_time_material_writer_of_a_counted_original_ordinary_component_pays_one_actual_affine_stationary_clock_on_the_exterior_reading_the_signed_generator_time_at_every_angle R c D e t tp ta target read J base up ε ep flow
 obtain ⟨τ,ρ,w₁,w₁p,aff,_,tr⟩:=the_same_actual_counted_gaussian_writer_realizes_its_invariant_angular_radial_clock_correction_and_its_unchanged_material_radius_on_the_full_stationary_orbits R c D e t tp ta target read J base up ε ep flow (fun r y=>Γ y/r) (fun r s y=>congrArg (·/r) (invariant s y))
 let w:=min w₀ w₁
 let X:=fun p:M=>((orientedStationaryTime up 1)*(τ p-v p))⁻¹
 have wp:0<w:=lt_min w₀p w₁p
 have native(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(s:ℝ)(y:↥c.val):X (J r (s,y))=r/Γ y ∧ τ (J r (s,y))=orientedStationaryTime up (s+Γ y/r):=by
   have a:=vr r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ s y
   have b:=(tr r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ s y).2
   refine ⟨?_,b⟩;dsimp only [X];rw [a,b]
   cases up <;> simp [orientedStationaryTime] <;> ring
 obtain ⟨k,co⟩:=c.property
 have cx:connectedComponent k=c.val:=co
 have geo:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geo.2.1)
 obtain ⟨K,hK⟩:=(isCompact_range gc).bddAbove
 let B:=max 1 K
 have bp:0<B:=zero_lt_one.trans_le (le_max_left _ _)
 refine ⟨τ,X,w,w/B,wp,div_pos wp bp,?_,native,?_⟩
 · intro z hz s
   refine ⟨(aff z hz s).1,?_⟩;dsimp only [X];rw [(aff z hz s).1,va z hz s];ring_nf
 · intro x hx s θ y p
   have yB:Γ y≤B:=(hK (mem_range_self y)).trans (le_max_right _ _)
   have r:Γ y*x∈Ioo (0:ℝ) w:=⟨mul_pos (gp y) hx.1,(mul_le_mul_of_nonneg_right yB hx.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ bp).mp hx.2)⟩
   have n:=native (Γ y*x) r (s-1/x) y
   refine ⟨n.1.trans (by field_simp [(gp y).ne']),n.2.trans (congrArg (orientedStationaryTime up) (by field_simp [hx.1.ne',(gp y).ne'];ring)),dens _ _⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_counted_degenerate_writer_realizes_its_final_positive_density_radius_and_its_exact_stationary_model_clock_on_the_entire_deep_angular_cylinder
