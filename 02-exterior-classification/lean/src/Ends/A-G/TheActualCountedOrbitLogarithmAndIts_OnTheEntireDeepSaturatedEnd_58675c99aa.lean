import C30RSeatEndsTheActualBareExteriorHasOneCountedEndRosterWhoseOrdinaryBranchesUseTheirGenuineNormalizedClocksAndTheirOwnPhysicalMetricAndFieldOnExactlyTheSameDisjointLogarithmicProducts
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- Subtraction of the original affine clock at the actual zero-time point of the very same counted orbit fixes its additive constant. -/
theorem the_zero_time_material_writer_of_a_counted_original_ordinary_component_pays_one_actual_affine_stationary_clock_on_the_exterior_reading_the_signed_generator_time_at_every_angle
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
   J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)):

 ∃v:M→ℝ,∃w>0,
   (∀p∈H.outside,∀s:ℝ,v (H.flow.eval s p)=s+v p) ∧
   ∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,v (J r (s,y))=orientedStationaryTime up s:=by
 classical
 let Q:=OrbitSpace H.flow H.outside
 let π:H.outside→Q:=H.actualOrbitProjection
 obtain ⟨told,_,aff⟩:=H.actualGlobalAffineTime
 let clock:=fun z:M=>if h:z∈H.outside then told ⟨z,h⟩ else 0
 have clk(p:H.outside):clock p.val=told p:=dif_pos p.property
 have shift(z:M)(hz:z∈H.outside)(s:ℝ):clock (H.flow.eval s z)=s+clock z:=by
   let p:H.actualOutsideOpen:=⟨z,hz⟩
   let f:H.actualOutsideOpen:=⟨H.flow.eval s z,H.outside_stationary s hz⟩
   exact (clk f).trans ((aff s p).trans (congrArg (s+·) (clk p).symm))
 let zero:=fun q:Q=>J (Real.exp (-(e q).1)) (0,(e q).2)
 let v:=fun z:M=>if h:z∈H.outside then clock z-clock (zero (π ⟨z,h⟩)) else 0
 have val(p:H.outside):v p.val=clock p.val-clock (zero (π p)):=dif_pos p.property
 let w:=min t ε
 refine ⟨v,w,lt_min tp ep,?_,?_⟩
 · intro z hz s
   let a:H.outside:=⟨z,hz⟩
   let b:H.outside:=⟨H.flow.eval s z,H.outside_stationary s hz⟩
   have same:π a=π b:=Quotient.sound (show (orbitSetoid H.flow H.outside).r a b from ⟨s,rfl⟩)
   change v b.val=s+v a.val
   rw [val b,val a,←same]
   change clock (H.flow.eval s z)-_=s+(clock z-_)
   rw [shift z hz s];ring
 · intro r rr s y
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
   have back:zero (π p)=J r (0,y₀):=by
     dsimp only [zero];rw [inv,e.right_inv mem];dsimp only [z,Prod.fst,Prod.snd]
     rw [neg_neg,Real.exp_log rr.1]
   change v p.val=a
   rw [val p,back]
   change clock (J r (s,y))-clock (J r (0,y₀))=a
   rw [←sh,shift _ h₀ a];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_zero_time_material_writer_of_a_counted_original_ordinary_component_pays_one_actual_affine_stationary_clock_on_the_exterior_reading_the_signed_generator_time_at_every_angle
