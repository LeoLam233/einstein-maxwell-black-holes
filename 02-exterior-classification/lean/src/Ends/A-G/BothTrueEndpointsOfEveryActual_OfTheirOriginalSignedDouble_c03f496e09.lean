import C30RSeatEndsAllPointwisePhysicalReceivingAndFlightConditionsPersistOnOneTrueOpenGermThroughoutTheClosedNormalizedExtremeSwitchIncludingTheUnroundedBandEndpointsR3
import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}


/-- The raw reader is the genuine old-home pullback on the original physical
overlap.  The cap reader is the installed nonlinear parameter-dependent seed,
not a formal interchange of the two sides. The matching identities hold on
open spacetime germs even at the endpoints of the closed transition band. -/
theorem every_genuine_signed_extreme_switch_has_both_its_actual_raw_and_its_actual_cap_readers_equal_on_open_germs_to_the_same_original_scaled_metric_and_its_physical_Ernst_limit
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,J i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)][IsManifold PC ∞ (Y j.1)](k:Y j.1)
    (V:ℝ→ℝ×Y j.1→M)(Γ:Y j.1→ℝ)(Φ:Y j.1×ℝ→Y j.1)(P:StationaryFlow (Y j.1))
    (σ l η:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (side:ℝ)(ss:side^2=1)(up:Bool)(orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L I){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (A₀:(i:Y j.1)→OriginalNativeChargedHorizonRoom H V i)(tr:Y j.1→ℝ×ℝ×ℝ)(s:ℝ)(sS:s∈Spar)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×Y j.1=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×Y j.1=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (gs:Continuous Γ)(ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
        mfderiv PC PC (chartAt Ω k) x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x))
    (forward:ContMDiffOn PC PC ∞ (θ j.1 j.2) (θ j.1 j.2).source)
    (back:ContMDiffOn PC PC ∞ (θ j.1 j.2).symm (θ j.1 j.2).target)
  (original:∀y∈(θ j.1 j.2).source,
    O.Γ j (1,(θ j.1 j.2) y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,(θ j.1 j.2) y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) v) (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) w)) ∧
    O.Y j (1,(θ j.1 j.2) y)=σ • deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t y)) 0 ∧
    O.W j (1,(θ j.1 j.2) y)=σ • mfderiv PC PC (θ j.1 j.2) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))
  (parameter:∀η:Ω,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr ((θ j.1 j.2).symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))

    (native:letI:=H.actualOrbitChartedSpace;∀p u,u∈(A.core p).source→u.val∈(extChartAt CutModel p).source ∧ L (A.core p u)=(extChartAt CutModel p) u.val)
    (b:Bool)(p₀:C30RBase H)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let E₀:=chartAt Ω k
    let a:=c30rTod5CanonicalTravelSlots
    let β:=fun w:E=>(a w).2.2
    let r:=fun w:E=>(a w).2.1
    let y:=fun w:E=>P.eval (-(a w).1/ε) (E₀.symm (β w))
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
    let Z:=fun w:E=>(actualAxisRepack (h w)).2
    let cap:=fun w:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack w).2
    let raw:=fun w:E=>c30rTod5RawFromOneActualOriginalHome N Q₀ C (.inr j) b p₀ s (actualAxisRepack w).2
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→Z z∈C.trueTransitionDomain (.inr j) (.inl (b,p₀))→
    r z∈Icc (1/2:ℝ) 1→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    actualCoordinatePull h raw=ᶠ[𝓝 z] restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s) ∧
    actualCoordinatePull h cap=ᶠ[𝓝 z] originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s:=by
  intro C ε E₀ a β r y h Z cap raw X ep deep ys tgt seam window late small
  have target(v:Ω)(hv:v∈Metric.ball (E₀ k) (A₀ k).d):v∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall hv))
  have near:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
      (A:=A) (L:=L) σ side g ε l η sign ss gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z deep (target _ deep) ys tgt window late small
  have abss:|side|=1:=by rcases sq_eq_one_iff.mp ss with hh|hh <;> simp [hh]
  have equality(w:E):P.eval (-(σ*(σ*(a w).1/ε))) (E₀.symm (β w))=y w:=by
    change P.eval _ _=P.eval (-(a w).1/ε) _
    congr 1
    field_simp;linear_combination -(a w).1*sign
  have ev:X=ᶠ[𝓝 z](c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C (.inr j)∘h):=by
    filter_upwards [near] with w hh
    rcases hh with ⟨_,wc,wy,wt,wp,wl,wh,_,_,_,_,_⟩
    exact (the_explicit_inverse_of_the_actual_charged_scaled_extreme_room_reads_the_identical_original_four_dimensional_event_on_either_positive_signed_switch_of_its_own_installed_cut N e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side abss w wt ep wp wc ((equality w).symm ▸ wy) wl (by rw [equality];exact wh)).symm
  have dh:∀ᶠ w in 𝓝 z,DifferentiableAt ℝ h w:=by
    filter_upwards [near] with w hh using hh.2.2.2.2.2.2.2.2.1
  refine ⟨the_actual_raw_side_of_the_installed_switch_is_the_literal_four_tensor_on_the_same_terminal_writer_after_its_genuine_spacetime_change_on_the_entire_positive_germ N Q₀ A L native (.inr j) p₀ b s h X z seam (Filter.Eventually.self_of_nhds dh) dh ev,?_⟩
  filter_upwards [near] with w hh
  rcases hh with ⟨bd,bt,yr,wt,wp,_,_,hr,_,_,_,_⟩
  have bx:E₀ (E₀.symm (β w))=β w:=E₀.right_inv bt
  have wx:=wr (E₀.symm (β w)) (E₀.map_target bt) (bx.symm ▸ bd)
  rw [bx] at wx
  exact the_table_of_sixteen_genuine_installed_extreme_cap_slots_at_each_positive_parameter_is_the_explicit_sharp_four_metric_of_the_same_original_gaussian_fields_after_the_true_signed_switch_inverse A₀ O F j s sS kind up σ side g ε orient sign ss gp ep gunit tunit P flow (fun t:ℝ×Y j.1=>Φ (t.2,t.1)) smoothW W₀ comm Γ tr iso invP ti (θ j.1 j.2) forward back original parameter k w bd yr (by linarith) wt (by rw [scale];exact hr) wx

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_signed_extreme_switch_has_both_its_actual_raw_and_its_actual_cap_readers_equal_on_open_germs_to_the_same_original_scaled_metric_and_its_physical_Ernst_limit
