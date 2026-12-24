import C30RTod5TheWholeOriginalExtremeAngularBodyPaysItsSameActualDensityClockGermsUniformlyAcrossAllPhysicalTimesR3
import C30RTod5TheTrueZeroClockReferenceEventsFillTheWholeStationarySaturationOfTheirOwnDeepCorotatingOrbitProductR2
import C30RTod5EveryActualNormalizedDegenerateCountingWriterOwnsItsLiteralSmoothZeroClockOrbitProductWithItsCompactCutReaders

namespace EMClassification.Tod4
open Set Filter Function Topology Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "X" => SpaceTimeModel
local notation "N₀" => C30RTod5GaussianChartModel
local notation "PC" => 𝓘(ℝ,E)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace X M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The two full radial and angular readings apply to the very Γ, W
and Gaussian writer that were selected for the charged physical
model. The true temporal derivative and its uniform relative
margins now belong to that same clock on its entire deep saturation. -/
theorem c30rTod5_the_fixed_original_degenerate_end_produces_its_actual_saturated_sharp_temporal_clock_and_the_same_normalized_clock_zero_filling_coordinates
    {H:ClassificationInput (M:=M) (S:=S)}{θ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H θ)
    (R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)(T:ℝ)(Tp:0<T)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace E ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (I:X≃L[ℝ]N₀):
    letI:=ch
    letI : IsManifold PC ∞ ↥c.val:=model.2.1
    let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)(Γ:↥c.val→ℝ),
      ContMDiff PC RModel ∞ Γ→(∀y,0<Γ y)→OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
      (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
      (∀i y,y∈ball (chartAt E i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ∘(chartAt E i).symm) y= -1)→
    ∀(W:ℝ→↥c.val→↥c.val),
      ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>W z.1 z.2)→
      (∀y,W 0 y=y)→(∀s t y,W (s+t) y=W s (W t y))→(∀s y,Γ (W s y)=Γ y)→
      (∀s y,Γ (D.P.eval s y)=Γ y)→
    (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,
      D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)→
    ∀(e:OpenPartialHomeomorph Q (ℝ×↥c.val))(b:ℝ),0<b→b<D.a→
      e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val)→
      (∀a,-Real.log b<a→IsClosed (e.symm '' (Ici a×ˢ(univ:Set ↥c.val))))→
      (∀a,-Real.log b<a→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-a)∧e.symm (a,y)=D.b (r,y))→
    ∀ δ>0,(∀r∈Ioo (0:ℝ) δ,∀y:↥c.val,
      let F:=fun w:ℝ×(ℝ×↥c.val)=>J w.1 w.2
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×↥c.val)) M,
        (r,0,y)∈U.source ∧ EqOn F U U.source ∧
        (∀z∈U.source,ContMDiffAt (RModel.prod (RModel.prod PC)) STModel ∞ F z ∧
          ContMDiffAt STModel (RModel.prod (RModel.prod PC)) ∞ U.symm (F z)))→
    let K:=RModel.prod PC
    ∃ (τ ρ:M→ℝ)(w B l:ℝ)(k:OpenPartialHomeomorph Q (ℝ×↥c.val)),
      0<w ∧ 0≤B ∧ k.target=Ioi l×ˢ(univ:Set ↥c.val) ∧ k.source⊆e.source ∧
      ContMDiffOn CutModel K ∞ k k.source ∧ ContMDiffOn K CutModel ∞ k.symm k.target ∧
      (∀p∈H.outside,∀s,τ (H.flow.eval s p)=s+τ p ∧ ρ (H.flow.eval s p)=ρ p) ∧
      (∀r∈Ioo (0:ℝ) w,∀s y,ρ (J r (s,y))=r/Γ y ∧ τ (J r (s,y))=orientedStationaryTime up (s+Γ y/r)) ∧
      (∀b>l,∀y:↥c.val,
        let p:=J (Γ y*Real.exp (-b)) (-Real.exp b,W b y)
        ∃h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ τ p=0 ∧ ρ p=Real.exp (-b)) ∧
      (∀s>l,IsClosed (k.symm '' (Ici s×ˢ(univ:Set ↥c.val))) ∧ IsOpen (k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))) ∧
        e.symm '' (Ioi (s+B)×ˢ(univ:Set ↥c.val))⊆k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)) ∧
        k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))⊆e.symm '' (Ioi (s-B)×ˢ(univ:Set ↥c.val))) ∧
      ∃ a≥l,
        let U:={q | q∈k.source ∧ a<(k q).1}
        ∃ clock:C30RTod5ActualDeepEndClock adm U (fun q=>(k q).1),
          clock.t=τ ∧ clock.ell=(fun m=> -Real.log (ρ m)) := by
  classical
  letI : ChartedSpace E ↥c.val:=ch
  letI : IsManifold PC ∞ ↥c.val:=model.2.1
  intro Q
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro J A Γ gs gp normalized owns bal W ws W₀ Wa Wi Pi base e b bp ba et closed read δ δp rooms K
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI : CompactSpace ↥c.val:=by
    obtain ⟨x,xp⟩:=c.property
    apply isCompact_iff_compactSpace.mp
    exact xp ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 x).2.1
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,p,_⟩:=model
    exact p
  have data:=model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,half,ε,ep,fl⟩:=data
  have flow:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,
    J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w):=by
    intro r rr w s
    exact (fl r ⟨(neg_lt_zero.mpr ep).trans rr.1,rr.2⟩ w).2.1 s
  obtain ⟨τ,ρ,w,B,l,k,wp,Bp,kt,ks,kF,kI,aff,native,event,late⟩:=
    c30rTod5_the_fixed_normalized_degenerate_counted_writer_owns_its_one_actual_zero_clock_in_both_original_smooth_orbit_directions_and_on_every_late_cut
      R c D J ps base up ε ep flow e b bp ba et closed read δ δp rooms Γ gs gp W ws W₀ Wa Wi Pi
  obtain ⟨δ',c₀,z,δ'p,c₀p,zp,price⟩:=
    c30rTod5_the_same_counted_extreme_stationary_writer_pays_both_uniform_smooth_future_and_matching_prices_of_its_own_density_corrected_time_and_depth
      R c up T Tp D ch u V N model I A Γ gs gp normalized owns bal τ ρ w wp native
  refine ⟨τ,ρ,w,B,l,k,wp,Bp,kt,ks,kF,kI,aff,native,event,late,?_⟩
  exact c30rTod5_the_original_zero_clock_flight_and_its_uniform_local_germs_supply_the_same_actual_cofinal_normalized_end_clock
    adm J D.P.eval Γ gp gs.continuous W up ε ep flow k l kt τ ρ aff event δ' c₀ z δ'p c₀p zp
    (fun r rr v y=>price y r rr v)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_original_degenerate_end_produces_its_actual_saturated_sharp_temporal_clock_and_the_same_normalized_clock_zero_filling_coordinates
