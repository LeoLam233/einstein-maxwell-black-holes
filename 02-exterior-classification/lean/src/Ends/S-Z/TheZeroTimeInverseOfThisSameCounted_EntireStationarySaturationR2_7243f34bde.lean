import C30RSeatEndsTheActualCountedOrbitLogarithmAndItsOwnZeroTimeExponentialDetermineOneOriginalStationaryAffineTimeThatReadsEveryCoRotatingMaterialTimeOnTheEntireDeepSaturatedEnd
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- A legitimate clock correction may depend on the original angle, as in
the degenerate Gamma/r clock. Its angular invariance is precisely what
makes the expression a function of the same orbit's zero-time label. -/
theorem the_same_actual_counted_gaussian_writer_realizes_its_invariant_angular_radial_clock_correction_and_its_unchanged_material_radius_on_the_full_stationary_orbits
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (t:ℝ)(tp:0<t)(ta:t<D.a)
 (target:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (read:∀a,-Real.log t<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
   v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
 (J:ℝ→ℝ×↥c.val→M)
 (base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
   D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
 (up:Bool)(ε:ℝ)(ep:0<ε)
 (flow:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
   J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
 (h:ℝ→↥c.val→ℝ)(hi:∀r s y,h r (D.P.eval s y)=h r y):
 ∃(τ ρ:M→ℝ)(w:ℝ),0<w ∧
  (∀z∈H.outside,∀s:ℝ,τ (H.flow.eval s z)=s+τ z ∧ ρ (H.flow.eval s z)=ρ z) ∧
  (∀z:H.outside,ρ z=Real.exp (-(e (H.actualOrbitProjection z)).1)) ∧
  ∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,
    ρ (J r (s,y))=r ∧ τ (J r (s,y))=orientedStationaryTime up (s+h r y):=by
 classical
 let Q:=OrbitSpace H.flow H.outside
 let π:H.outside→Q:=H.actualOrbitProjection
 obtain ⟨v,vw,vp,aff,vphys⟩:=the_zero_time_material_writer_of_a_counted_original_ordinary_component_pays_one_actual_affine_stationary_clock_on_the_exterior_reading_the_signed_generator_time_at_every_angle R c D e t tp ta target read J base up ε ep flow
 let rho:=fun q:Q=>Real.exp (-(e q).1)
 let bias:=fun q:Q=>orientedStationaryTime up (h (rho q) (e q).2)
 let ρ:=fun z:M=>if hz:z∈H.outside then rho (π ⟨z,hz⟩) else 0
 let τ:=fun z:M=>v z+(if hz:z∈H.outside then bias (π ⟨z,hz⟩) else 0)
 have rread(z:H.outside):ρ z.val=rho (π z):=dif_pos z.property
 have tread(z:H.outside):τ z.val=v z.val+bias (π z):=by dsimp only [τ];rw [dif_pos z.property]
 let w:=min t ε
 refine ⟨τ,ρ,min w vw,lt_min (lt_min tp ep) vp,?_,rread,?_⟩
 · intro z hz s
   let p:H.outside:=⟨z,hz⟩
   let q:H.outside:=⟨H.flow.eval s z,H.outside_stationary s hz⟩
   have same:π p=π q:=Quotient.sound (show (orbitSetoid H.flow H.outside).r p q from ⟨s,rfl⟩)
   change τ q.val=s+τ p.val ∧ ρ q.val=ρ p.val
   rw [tread,tread,rread,rread,←same];change v (H.flow.eval s z)+_=s+(v z+_) ∧ _=_
   rw [aff z hz s];exact ⟨add_assoc ..,rfl⟩
 · intro r rr' s y
   have rr:r∈Ioo (0:ℝ) w:=⟨rr'.1,rr'.2.trans_le (min_le_left _ _)⟩
   let y₀:=D.P.eval (-s) y
   have undo:D.P.eval s y₀=y:=by dsimp [y₀];rw [←D.P.add,add_neg_cancel,D.P.zero]
   let a:=orientedStationaryTime up s
   have sh:H.flow.eval a (J r (0,y₀))=J r (s,y):=by
     simpa only [zero_add,undo] using (flow r ⟨rr.1,rr.2.trans_le (min_le_right _ _)⟩ (0,y₀) s).symm
   have rt:r<t:=rr.2.trans_le (min_le_left _ _)
   let u:↥(Ioo (0:ℝ) D.a):=⟨r,rr.1,rt.trans ta⟩
   obtain ⟨h₀,rb⟩:=base (u,y₀)
   let p₀:H.outside:=⟨J r (0,y₀),h₀⟩
   let p:H.outside:=⟨J r (s,y),sh ▸ H.outside_stationary a h₀⟩
   have same:π p₀=π p:=Quotient.sound (show (orbitSetoid H.flow H.outside).r p₀ p from ⟨a,sh⟩)
   have lt:-Real.log t< -Real.log r:=neg_lt_neg ((Real.log_lt_log_iff rr.1 tp).mpr rt)
   let z:=(-Real.log r,y₀)
   have mem:z∈e.target:=by rw [target];exact ⟨lt,mem_univ _⟩
   obtain ⟨u',vr,old⟩:=read _ lt y₀
   have vu:u'=u:=Subtype.ext (by simpa only [neg_neg,Real.exp_log rr.1] using vr)
   have inv:π p=e.symm z:=same.symm.trans (rb.symm.trans (by simpa only [vu] using old.symm))

   have look:e (π p)=z:=by rw [inv,e.right_inv mem]
   have rv:rho (π p)=r:=by dsimp only [rho];rw [look];exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log rr.1)
   have ang:(e (π p)).2=y₀:=congrArg Prod.snd look
   have vh:v p.val=orientedStationaryTime up s:=vphys r ⟨rr'.1,rr'.2.trans_le (min_le_right _ _)⟩ s y
   change ρ p.val=r ∧ τ p.val=_
   rw [rread,tread,rv,vh];refine ⟨rfl,?_⟩
   dsimp only [bias];rw [rv,ang,hi r (-s) y];cases up <;> simp [orientedStationaryTime,add_comm]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_counted_gaussian_writer_realizes_its_invariant_angular_radial_clock_correction_and_its_unchanged_material_radius_on_the_full_stationary_orbits
