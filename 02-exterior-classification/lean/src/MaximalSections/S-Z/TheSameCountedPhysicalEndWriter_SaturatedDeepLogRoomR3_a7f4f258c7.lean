import C30RSeatEndsTheZeroTimeInverseOfThisSameCountedAngularComponentRealizesItsOriginalAngularInvariantRadialClockCorrectionAndRadiusAsActualScalarsOnTheEntireStationarySaturationR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Any event over a sufficiently deep point of the one counted log
collar is written by its original material chart at the literal
positive radius `exp(-depth)`. The material time need not be
bounded. This does not replace the native angle field or a chart
on a different stationary quotient. -/
theorem c30rTod5_every_original_event_over_the_actual_counted_deep_log_collar_is_the_same_material_writer_at_its_native_positive_radius
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) (D:PhysicalReferenceForOneOriginalMark R c)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b w:ℝ) (bp:0<b) (wb:w≤b) (ε:ℝ) (we:w≤ε)
    (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀a,-Real.log b<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
      v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y))
    (J:ℝ→ℝ×↥c.val→M)
    (base:∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
      D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)
    (up:Bool)
    (flow:∀r∈Ioo (0:ℝ) ε,∀v:ℝ×↥c.val,∀s,
      J r (v.1+s,D.P.eval s v.2)=H.flow.eval (orientedStationaryTime up s) (J r v))
    (p:H.actualOutsideOpen) (loc:H.actualOrbitProjection p∈e.source)
    (deep:Real.exp (-(e (H.actualOrbitProjection p)).1)<w) :
    let q:=H.actualOrbitProjection p
    let r:=Real.exp (-(e q).1)
    r∈Ioo (0:ℝ) w ∧ ∃s:ℝ,∃y:↥c.val,
      J r (s,y)=p.val ∧ y=D.P.eval s (e q).2 := by
  intro q r
  have rp : 0<r := Real.exp_pos _
  have rd : r<w := deep
  have rε : r∈Ioo (0:ℝ) ε := ⟨rp,rd.trans_le we⟩
  have t : -Real.log b<(e q).1 := by
    have e' : e q∈e.target := e.map_source loc
    rw [target] at e'
    exact e'.1
  obtain ⟨u,uv,readq⟩:=read (e q).1 t (e q).2
  obtain ⟨P₀,out⟩:=base (u,(e q).2)
  let q₀:H.outside := ⟨J u.val (0,(e q).2),P₀⟩
  have q' : q=H.actualOrbitProjection q₀ := by
    exact (e.left_inv loc).symm.trans (readq.trans out)
  have equivalent : (orbitSetoid H.flow H.outside).r q₀ p :=
    Quotient.exact q'.symm
  obtain ⟨k,hk⟩ := equivalent
  let s := orientedStationaryTime up k
  have sk : orientedStationaryTime up s=k := by
    cases up <;> simp [s,orientedStationaryTime]
  let y := D.P.eval s (e q).2
  have hit : J r (s,y)=p.val := by
    have e' := flow r rε (0,(e q).2) s
    rw [zero_add,sk] at e'
    have hr : H.flow.eval k (J r (0,(e q).2))=p.val := by
      have hk₀ : H.flow.eval k (J u.val (0,(e q).2))=p.val := hk
      have ur : u.val=r := uv
      rw [ur] at hk₀
      exact hk₀
    exact e'.trans hr
  exact ⟨⟨rp,rd⟩,s,y,hit,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_original_event_over_the_actual_counted_deep_log_collar_is_the_same_material_writer_at_its_native_positive_radius