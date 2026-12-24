import C30RSeatEndsBothTrueEndpointsOfEveryActualCanonicalExtremeSwitchReadTheSamePhysicalRawFourMetricAndTheExactParameterizedCapLimitOnAWholeOpenGermOfTheirOriginalSignedDouble
import C30RSeatEndsTheLiteralCutoffOfTheInstalledRadialDoubleInBothGenuinePagesHasOneFixedRatioProfileAndAnActualUniformFirstDerivativeIndependentOfTheLateCut
import C30RTod5TheRegisteredOriginalCollarGeometryAndEndModelsProduceTheWholePhysicalDoubleR4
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
theorem the_actual_room_book_of_the_installed_original_double_pays_all_three_written_extreme_switch_germs_and_the_whole_true_coordinate_cocycle_on_either_closed_transition_page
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

    (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
    (installed:∀q x,book.model q s x=F.producesIntrinsicCaps.writtenModel q s x)
    (first:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (last:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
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
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
    let B:=book.physicalRoomBook (b,p₀) j
    let W:=B.physicalFilling
    let location:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,J i):=.switch j (b,p₀)
    let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
    let Jac:=actualChartJacobian h
    let pos:=fun w:E=>C.chart (W.home location) (pts w)
    let pull:=fun (U:SpaceModel→Matrix Ix4 Ix4 ℝ) (w:E)=>(Jac w).transpose * U (pos w) * Jac w
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→pts z∈W.room location→
    (r z∈Icc (1/2:ℝ) 1)→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    (∀ᶠ w in 𝓝 z,pts w∈W.room location ∧ IsUnit (Jac w).det ∧ Jac w 0 0≠0 ∧ ∀i:Ix3,Jac w 0 i.succ=0) ∧
    pull (W.G location s)=ᶠ[𝓝 z] restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s) ∧
    pull (W.M location s)=ᶠ[𝓝 z] originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s ∧
    (fun w=>W.cut location (pos w))=ᶠ[𝓝 z] originalPhysicalRatioCutoffProfile false:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep deep ys target area window late small
  have home:W.home location=.inr j:=rfl
  have kindW:B.kind location=.switch (R.label j):=rfl
  have good(v:Ω)(hv:v∈Metric.ball (E₀ k) (A₀ k).d):v∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall hv))
  have near:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
      (A:=A) (L:=L) σ side g ε l η sign ss gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z deep (good _ deep) ys target window late small
  have hz:DifferentiableAt ℝ h z:=near.self_of_nhds.2.2.2.2.2.2.2.2.1
  have zc:ContinuousAt Z z:=continuous_snd.continuousAt.comp (actualAxisRepack.continuous.continuousAt.comp hz.continuousAt)
  have ptc:ContinuousAt pts z:=((C.chart (.inr j)).continuousOn_symm.continuousAt ((C.chart (.inr j)).open_target.mem_nhds target)).comp zc
  have inroom:∀ᶠ w in 𝓝 z,pts w∈W.room location:=ptc ((W.openRoom location).mem_nhds area)
  have posEq(w:E)(wt:Z w∈(C.chart (.inr j)).target):pos w=Z w:=by
    change C.chart (W.home location) ((C.chart (.inr j)).symm (Z w))=_
    rw [home,(C.chart (.inr j)).right_inv wt]
  have on0:(pts z)∈(C.chart (.inr j)).source:=(C.chart (.inr j)).map_target target
  have old:(pts z)∈(C.chart (.inl (b,p₀))).source:=B.oldInside location (by rw [kindW];trivial) area
  have seam:Z z∈C.trueTransitionDomain (.inr j) (.inl (b,p₀)):=by
    have read:=(C.true_transition_reads_the_same_point (.inr j) (.inl (b,p₀)) (pts z) on0 old).1
    rwa [(C.chart (.inr j)).right_inv target] at read
  obtain ⟨gr,mr⟩:=every_genuine_signed_extreme_switch_has_both_its_actual_raw_and_its_actual_cap_readers_equal_on_open_germs_to_the_same_original_scaled_metric_and_its_physical_Ernst_limit N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book.native b p₀ z ep deep ys target seam window late small
  have sg:σ≠0:=by intro q;rw [q] at sign;norm_num at sign
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [near,inroom] with w hh hw
    rcases hh with ⟨_,_,_,_,_,_,_,_,_,unit,time,space⟩
    exact ⟨hw,unit,(show Jac w 0 0≠0 by rw [show Jac w 0 0=σ/ε from time];exact div_ne_zero sg ep.ne'),space⟩
  · filter_upwards [near,gr] with w hh eq
    change (Jac w).transpose * (W.G location s (pos w)) * Jac w=_
    rw [posEq w hh.2.2.2.1]
    exact eq
  · filter_upwards [near,mr] with w hh eq
    change (Jac w).transpose * (W.M location s (pos w)) * Jac w=_
    rw [posEq w hh.2.2.2.1]
    change (Jac w).transpose * book.model j s (Z w) * Jac w=_
    rw [installed];exact eq
  · refine (the_cutoff_of_the_actual_installed_original_filling_and_its_differential_are_exactly_independent_of_the_true_radius_and_page_in_each_scaled_ratio_chart B location (R.label j) kindW false ε g ep gp pts z first last ?_).1
    filter_upwards [near,inroom] with w hh room
    refine ⟨room,?_⟩
    have read:C.chart (.inr j) (pts w)=Z w:=(C.chart (.inr j)).right_inv hh.2.2.2.1
    have axis:(pts w).val.1=(L.symm (Z w)).1:=by
      rw [←read];change _=(L.symm (L (A.writtenDoubleChart (.inr j) (pts w)))).1
      rw [L.symm_apply_apply];rfl
    have unsigned:|(pts w).val.1|=D.radius (pts w).val.2.val:=by
      obtain ⟨⟨b',q⟩,eq⟩:=(pts w).property
      have f:(pts w).val.1=(if b' then D.radius q.val else -D.radius q.val):=(congrArg Prod.fst eq).symm
      have gq:q=(pts w).val.2:=congrArg Prod.snd eq
      have non : 0 ≤ D.radius q.val := A.dnonneg q
      rw [f,←gq];cases b' <;>simpa only [Bool.false_eq_true,if_false,if_true,abs_neg] using abs_of_nonneg non
    change D.radius (pts w).val.2.val=g*ε*(axisRead 1 w-1/4)
    rw [←unsigned,axis]
    have u:(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4):=by
      dsimp only [Z,h,actualChargedExtremeSignedSwitchInverse]
      simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply];rfl
    have abss:|side|=1:=by rcases sq_eq_one_iff.mp ss with hs|hs <;> simp [hs]
    have rm:0<axisRead 1 w-1/4:=sub_pos.mpr hh.2.2.2.2.1
    rw [u];simp only [abs_mul,abss,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos rm]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_room_book_of_the_installed_original_double_pays_all_three_written_extreme_switch_germs_and_the_whole_true_coordinate_cocycle_on_either_closed_transition_page
