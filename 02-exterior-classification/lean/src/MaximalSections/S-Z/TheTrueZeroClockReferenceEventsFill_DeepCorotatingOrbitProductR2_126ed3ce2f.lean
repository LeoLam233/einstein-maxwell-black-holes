import C30RTod5TheActualGaussianCoordinateVectorIsTheSameExponentiatedRadialVelocityAndCarriesTheOriginalTimeOrientationR4
import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms

namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A true zero-clock event is not assumed to be an arbitrary section
of a new product. Its original stationary orbit is exactly the one
named by the new angular/depth chart, so it determines the same
physical density radius on every event of that orbit. -/
theorem c30rTod5_the_actual_zero_clock_reference_writes_each_event_of_the_same_deep_corotated_orbit_as_its_true_gaussian_material_flight
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][CompactSpace C]
    (J:ℝ→ℝ×C→M)(P:ℝ→C→C)(Γ:C→ℝ)(gp:∀y,0<Γ y)(gc:Continuous Γ)(W:ℝ→C→C)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×C,∀s,J r (w.1+s,P s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (l:ℝ)(kt:k.target=Ioi l×ˢ(univ:Set C))(τ ρ:M→ℝ)
    (aff:∀p∈H.outside,∀s,τ (H.flow.eval s p)=s+τ p ∧ ρ (H.flow.eval s p)=ρ p)
    (event:∀b>l,∀y:C,
      let p:=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
      ∃h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ τ p=0 ∧ ρ p=Real.exp (-b))
    (w:ℝ)(wp:0<w):
    ∃a≥l,∀ p:H.actualOutsideOpen,
      let q:=H.actualOrbitProjection p
      let b:=(k q).1
      q∈k.source→a<b→
      (∃r∈Ioo (0:ℝ) w,∃v:ℝ,∃y:C,J r (v,y)=p.val) ∧ ρ p.val=Real.exp (-b) := by
  classical
  obtain ⟨B,BB⟩:=isCompact_univ.exists_bound_of_continuousOn gc.continuousOn
  let b₀:=max B 1
  have bP:0<b₀:=one_pos.trans_le (le_max_right _ _)
  have bound(y:C):Γ y≤b₀:=by
    have h:=BB y (mem_univ y)
    rw [Real.norm_eq_abs,abs_of_pos (gp y)] at h
    exact h.trans (le_max_left _ _)
  let δ:=min ε w
  have δp:0<δ:=lt_min ep wp
  let a:=max l (-Real.log (δ/b₀))
  refine ⟨a,le_max_left _ _,?_⟩
  intro p q b qs ab
  let y:=(k q).2
  have bl:l<b:=(le_max_left _ _).trans_lt ab
  have small:Real.exp (-b)<δ/b₀:=by
    have e: -Real.log (δ/b₀)<b:=(le_max_right _ _).trans_lt ab
    exact (Real.exp_lt_exp.mpr (by linarith only [e] : -b<Real.log (δ/b₀))).trans_eq
      (Real.exp_log (div_pos δp bP))
  let r:=Γ y*Real.exp (-b)
  have rp:0<r:=mul_pos (gp y) (Real.exp_pos _)
  have rs:r<δ:=((mul_le_mul_of_nonneg_right (bound y) (Real.exp_pos _).le).trans_lt
    (mul_lt_mul_of_pos_left small bP)).trans_eq (by rw [mul_comm,div_mul_cancel₀ δ bP.ne'])
  let v:= -Real.exp b
  let p₀:=J r (v,W b y)
  obtain ⟨h,ref,t₀,r₀⟩:=event b bl y
  let x₀:H.actualOutsideOpen:=⟨p₀,h⟩
  have base:H.actualOrbitProjection x₀=H.actualOrbitProjection p:=
    ref.symm.trans (k.left_inv qs)
  obtain ⟨s,sread⟩:=Quotient.exact base
  change H.flow.eval s p₀=p.val at sread
  let t:=orientedStationaryTime up s
  have sig:orientedStationaryTime up t=s:=by cases up <;> simp [t,orientedStationaryTime]
  have same:J r (v+t,P t (W b y))=p.val:=by
    rw [flight r ⟨rp,rs.trans_le (min_le_left _ _)⟩ (v,W b y) t,sig]
    exact sread
  have value:ρ p.val=Real.exp (-b):=by
    rw [←sread,(aff p₀ h s).2]
    exact r₀
  exact ⟨⟨r,⟨rp,rs.trans_le (min_le_right _ _)⟩,v+t,P t (W b y),same⟩,value⟩

theorem c30rTod5_the_original_zero_clock_flight_and_its_uniform_local_germs_supply_the_same_actual_cofinal_normalized_end_clock
    {H:ClassificationInput (M:=M) (S:=S)}{θ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H θ)
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (J:ℝ→ℝ×C→M)(P:ℝ→C→C)(Γ:C→ℝ)(gp:∀y,0<Γ y)(gc:Continuous Γ)(W:ℝ→C→C)
    (up:Bool)(ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×C,∀s,J r (w.1+s,P s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w))
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (l:ℝ)(kt:k.target=Ioi l×ˢ(univ:Set C))(τ ρ:M→ℝ)
    (aff:∀p∈H.outside,∀s,τ (H.flow.eval s p)=s+τ p ∧ ρ (H.flow.eval s p)=ρ p)
    (event:∀b>l,∀y:C,
      let p:=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
      ∃h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ τ p=0 ∧ ρ p=Real.exp (-b))
    (w c z:ℝ)(wp:0<w)(cp:0<c)(zp:0<z)
    (price:∀r∈Ioo (0:ℝ) w,∀v:ℝ,∀y:C,
      let p:=J r (v,y)
      let ℓ:=fun m:M=> -Real.log (ρ m)
      ContMDiffAt STModel RModel ∞ τ p ∧ ContMDiffAt STModel RModel ∞ ℓ p ∧
      (∀k:TVec p,FutureCausal H.g H.timeDirection p k→0<actualStationaryRealTangent (mfderiv STModel RModel τ p k)) ∧
      ∃ L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let T:=fderiv ℝ (actualGraphWriteOwnEndClock p L τ) 0
        let R:=fderiv ℝ (actualGraphWriteOwnEndClock p L ℓ) 0
        Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L ∧ ‖R‖≤z*‖T‖):
    ∃ a≥l,
      let U:={q | q∈k.source ∧ a<(k q).1}
      ∃ E:C30RTod5ActualDeepEndClock D U (fun q=>(k q).1),
        E.t=τ ∧ E.ell=(fun m=> -Real.log (ρ m)) := by
  obtain ⟨a,al,actual⟩:=
    c30rTod5_the_actual_zero_clock_reference_writes_each_event_of_the_same_deep_corotated_orbit_as_its_true_gaussian_material_flight
      J P Γ gp gc W up ε ep flight k l kt τ ρ aff event w wp
  refine ⟨a,al,?_⟩
  intro U
  let ℓ:=fun m:M=> -Real.log (ρ m)
  have height(p:H.actualOutsideOpen)(h:H.actualOrbitProjection p∈U):
      ℓ p.val=(k (H.actualOrbitProjection p)).1:=by
    change -Real.log (ρ p.val)=_
    rw [(actual p h.1 h.2).2,Real.log_exp,neg_neg]
  let E:=c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs D U (fun q=>(k q).1) τ ℓ c z cp zp
    height (fun p _ s=>(aff p.val p.property s).1) (by
      intro p h
      obtain ⟨r,rr,v,y,eq⟩:=(actual p h.1 h.2).1
      exact eq ▸ price r rr v y)
  exact ⟨E,rfl,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_zero_clock_reference_writes_each_event_of_the_same_deep_corotated_orbit_as_its_true_gaussian_material_flight
#print axioms EMClassification.Tod4.c30rTod5_the_original_zero_clock_flight_and_its_uniform_local_germs_supply_the_same_actual_cofinal_normalized_end_clock
