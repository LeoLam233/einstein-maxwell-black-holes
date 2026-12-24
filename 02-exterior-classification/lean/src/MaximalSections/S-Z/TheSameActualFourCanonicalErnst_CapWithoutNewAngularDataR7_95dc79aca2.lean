import C30RTod5TheActualCanonicalAngularCapFieldsInTheSameHeterogeneousBookR6
import C30RTod5OneTrueRoundOuterScreenAndTheExactlyRecordedInnerFieldsWriteTheirOwnHeterogeneousPhysicalCapGeometryR6
import C30RSeatEndsAllFourUnchangedPhysicalClockZeroWritersCarryTheSameSmoothCanonicalThreePotentialTraceOnTheirOwnGenuineChosenAngularAtlasR3
import C30RSeatEndsEveryAngularLabelOfTheAlreadyInstalledCountedFillingAtlasAndItsOwnExactCofinalLogDepthsSuppliesTheRealCycleFillingNeededByThePhysicalPressureComparison

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.ChartCovariance Tod3.Recovery
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

local notation "OrbitQ" => C30RBase H
local instance : ChartedSpace SpaceModel OrbitQ := H.actualOrbitChartedSpace
local instance : IsManifold CutModel ∞ OrbitQ := H.actualOrbitIsManifold
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)

private theorem tod5_same_literal_angular_book_of_four_equal_fields
    {I:Type*}{Y V:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)]
    [∀i,NormedSpace ℝ (V i)][∀i,ChartedSpace (V i) (Y i)]
    (G G':C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y)
    (h:∀i s y,G.Γ i s y=G'.Γ i s y ∧ G.γ i s y=G'.γ i s y ∧
      G.Yfield i s y=G'.Yfield i s y ∧ G.Wfield i s y=G'.Wfield i s y):
    G=G':=by
  have a:G.Γ=G'.Γ:=funext (fun i=>funext (fun s=>funext (fun y=>(h i s y).1)))
  have b:G.γ=G'.γ:=funext (fun i=>funext (fun s=>funext (fun y=>(h i s y).2.1)))
  have c:G.Yfield=G'.Yfield:=funext (fun i=>funext (fun s=>funext (fun y=>(h i s y).2.2.1)))
  have d:G.Wfield=G'.Wfield:=funext (fun i=>funext (fun s=>funext (fun y=>(h i s y).2.2.2)))
  cases G
  cases G'
  dsimp only at a b c d
  cases a
  cases b
  cases c
  cases d
  rfl

variable (R:OriginalC30RSignedDegreeSection H)
local notation "EndIx" => (edgeComponents R.sectionSet)
local notation "EndY" => (fun i:EndIx=>↥i.val)
local notation "Idx" => (Option EndIx)
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "EndV" => (C30RTod5SharpRimVectorModel (I:=EndIx))

set_option maxHeartbeats 0 in
/-- The same recorded original end screens are deformed by the unique
three potential traces of their own actual clock-zero readers. The
heterogeneous filling atlas is exactly the old one, including the round
outer book; neither an angular chart nor a physical end is reselected. -/
theorem c30rTod5_the_same_counted_cap_screens_and_the_true_original_Ernst_trace_on_their_own_zero_cuts_pay_the_actual_positive_closed_parameter_angular_book
    [Finite EndIx](adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:EndIx,PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars OrbitQ Idx)
    (e:∀i:EndIx,OpenPartialHomeomorph OrbitQ (ℝ×EndY i))
    (U:∀i:EndIx,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=EndY i) old (some i))
    (J₀:∀i:EndIx,ℝ→EndY i→M)(a:Idx→ℝ)
    (C:ActualGraphNativeLogClockCollars OrbitQ Idx)
    (B:letI:=H.actualOrbitChartedSpace; C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) EndY)
    (logs:∀i,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted)
    (rooms:∀i,(C.room i:Set OrbitQ)=(B.log i).source)
    (depth:∀i,C.depth i=fun q=>(B.log i q).1)
    (late:∀i,(U i).cut≤a (some i))
    (event:∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y)
    (strong:∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
      adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i))
    (X:∀i:EndIx,letI:ChartedSpace Ω (EndY i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (EndY i))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=EndV) Ang)
    (inner:letI:=B.ch;letI (i:EndIx):ChartedSpace Ω (EndY i):=B.ch (some i);∀i:EndIx,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
      G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)
    (outer:letI:=B.ch;letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
      ∀s y,G.Γ none s y=1 ∧ G.γ none s y=
      @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
       G.Yfield none s y=0 ∧ G.Wfield none s y=0)
    (outerSmooth:letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
      let EndIxₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
      let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
      ContMDiff EndIxₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) EndIxₙ ∞ lift.symm):
    letI:=B.ch
    ∃tr:∀i:EndIx,EndY i→ℝ×ℝ×ℝ,
    (∀i y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr i y))) ∧
    let tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ:=fun i=>i.casesOn (fun _=>0) tr
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) tre
    (∀i,∀s∈Icc (0:ℝ) 1,∀y,0<G'.Γ i s y ∧ (∀u v,G'.γ i s y u v=G'.γ i s y v u) ∧ ∀v,v≠0→0<G'.γ i s y v v) ∧
    (∀j:Σi:Idx,Ang i,
      let U₀:=Icc (0:ℝ) 1×ˢ(B.angle j.1 j.2).target
      ContDiffOn ℝ ∞ (G'.capGamma B.angle j) U₀ ∧ ContDiffOn ℝ ∞ (G'.capScreen B.angle j) U₀ ∧
      ContDiffOn ℝ ∞ (G'.capY B.angle j) U₀ ∧ ContDiffOn ℝ ∞ (G'.capW B.angle j) U₀) ∧
    ∀i y,G'.Γ i 1 y=G.Γ i 1 y ∧ G'.γ i 1 y=G.γ i 1 y ∧ G'.Yfield i 1 y=G.Yfield i 1 y ∧ G'.Wfield i 1 y=G.Wfield i 1 y:=by
  classical
  letI:Fintype EndIx:=Fintype.ofFinite EndIx
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI : ∀i:Idx,ChartedSpace (EndV i) (Ang i):=B.ch
  letI (i:EndIx):ChartedSpace Ω (EndY i):=B.ch (some i)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  have obtainTrace(i:EndIx):∃tr:EndY i→ℝ×ℝ×ℝ,
      ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧
      ∀y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr y)):=by
    obtain ⟨z,hz⟩:=i.property
    have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
    letI:CompactSpace (EndY i):=isCompact_iff_compactSpace.mp (hz ▸ (parts.2.1 z).2.1)
    let y₀:EndY i:=⟨z,(show connectedComponent z=i.val from hz) ▸ mem_connectedComponent⟩
    have cycles:=every_inner_angular_label_of_the_actual_sharp_filling_atlas_and_its_own_original_logarithmic_exhaustion_fills_every_one_of_its_genuine_mod_two_cycles_without_another_chart_choice
      H C B rooms depth i y₀
    obtain ⟨tr,trS,lim⟩:=
      each_of_the_four_actual_clock_zero_readers_of_one_canonical_roster_carries_its_own_smooth_original_potential_triple_without_an_external_horizon_value
        adm N Qe R P i (D i) (e i) (U i) (J₀ i) (a (some i)) (late i) (event i) cycles (strong i)
    have trS':ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr:=by
      have eq: (U i).charted=B.ch (some i):=(logs i).2.symm
      exact (congrArg (fun χ:ChartedSpace Ω (EndY i)=>letI:=χ;ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr) eq).mp trS
    exact ⟨tr,trS',by simpa only [←qa,←qb,←qψ] using lim⟩
  choose tr trS trL using obtainTrace
  refine ⟨tr,trL,?_⟩
  let tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ:=fun i=>i.casesOn (fun _=>0) tr
  let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) tre
  obtain ⟨Z,zout,zin,zp,zs⟩:=
    c30rTod5_the_same_registered_typed_angular_fields_pay_all_original_cap_overlap_inputs_in_their_existing_heterogeneous_rooms B outerSmooth X
  have fields:∀i s y,Z.Γ i s y=G.Γ i s y ∧ Z.γ i s y=G.γ i s y ∧ Z.Yfield i s y=G.Yfield i s y ∧ Z.Wfield i s y=G.Wfield i s y:=by
    intro i s y
    cases i with
    | none =>
      obtain ⟨a,b,c,d⟩:=zout s y
      obtain ⟨a',b',c',d'⟩:=outer s y
      exact ⟨a.trans a'.symm,b.trans b'.symm,c.trans c'.symm,d.trans d'.symm⟩
    | some i=>
      obtain ⟨a,b,c,d⟩:=zin i s y
      obtain ⟨a',b',c',d'⟩:=inner i s y
      exact ⟨a.trans a'.symm,b.trans b'.symm,c.trans c'.symm,d.trans d'.symm⟩
  have zeq:Z=G:=tod5_same_literal_angular_book_of_four_equal_fields Z G fields
  rw [zeq] at zp zs
  have treS(j:Σi:Idx,Ang i):ContDiffOn ℝ ∞ (fun z:Ω=>tre j.1 ((B.angle j.1 j.2).symm z)) (B.angle j.1 j.2).target:=by
    rcases j with ⟨i,y⟩
    cases i with
    | none => exact contDiffOn_const
    | some i => exact contMDiffOn_iff_contDiffOn.mp ((trS i).comp_contMDiffOn (B.angleInvSmooth (some i) y))
  have p:=c30rTod5_the_same_true_heterogeneous_angles_and_their_native_ernst_potential_traces_pay_the_actual_closed_parameter_cap_fields
    G (fun i:Idx=>i.isSome) tre B.angle B.angleSmooth B.angleInvSmooth zp treS zs
  refine ⟨p.1,p.2,?_⟩
  intro i y
  have l:actualAngularCapJitter (1:ℝ)=0:=by norm_num [actualAngularCapJitter]
  have f(x e m w:ℝ):actualAngularCapCanonicalFactor 1 x e m w=1:=by
    have t:actualAngularCapCanonicalD 1 x e m w=1:=by unfold actualAngularCapCanonicalD;ring
    simp [actualAngularCapCanonicalFactor,t,l]
  cases i <;> simp [c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,f,l,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,zero_mul,sub_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_counted_cap_screens_and_the_true_original_Ernst_trace_on_their_own_zero_cuts_pay_the_actual_positive_closed_parameter_angular_book
