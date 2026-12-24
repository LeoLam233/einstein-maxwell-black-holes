import C30RSeatSpin.OriginalPhysicalTheSameRegisteredPositiveEndDrawsItsRegularCollarAndKeepsEveryActualLocalPhysicalReader
import C30RSeatSpin.OriginalPhysicalTheSameThreeCountedPositiveCapsKeepTheirOwnFullSignedPhysicalWritersAndActualNativeAngularReaders
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.StationaryPrimitive Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- One already registered angular mark of the same uncut section retains
its physical raw fields, both native angular directions, and its actual
signed parameter-zero limit. -/
def C30RTod2PositiveEndLocalRegisteredSameFinalRootAndRawFields
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {Y₁:Type*}[TopologicalSpace Y₁](ch:ChartedSpace Ω Y₁)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y₁))(p act:StationaryFlow Y₁)
    (speed κ l:ℝ)(w:C30RBase H→ℝ)(B₀:ℝ)(y:Y₁):Prop:=
    letI:ChartedSpace Ω Y₁:=ch
    ∃(k:OpenPartialHomeomorph Y₁ Ω)(X:ST→M)(g:ℝ→Cov2)(g₁:Cov2)(O:Opens ST)(μ ν:ℝ),
      y∈k.source ∧ ContMDiffOn I₂ I₂ ∞ k.symm k.target ∧ ContMDiffOn I₂ I₂ ∞ k k.source ∧
      c30rTod6NativeFiniteClockPhase act speed speed=p ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧
      C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k p X g g₁ O κ μ ν speed l (k y) ∧
      C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k p X g κ μ ν speed (k y) w B₀ ∧
      C30RTod2PrescribedFiniteWriterHasItsOwnActualRawPhysicalFields H X (c30rTod5LiftArmScreen (k y))

/-- The chosen compact root sequence pays both the full original regular
positive collar and every prescribed local signed field reader. -/
def C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {Y₁:Type*}[TopologicalSpace Y₁](ch:ChartedSpace Ω Y₁)
    (e e₀:OpenPartialHomeomorph (C30RBase H) (ℝ×Y₁))(p act:StationaryFlow Y₁)
    (speed κ l:ℝ)(w:C30RBase H→ℝ):Prop:=
    ∃b₀ B₀:ℝ,0≤B₀ ∧ speed^2=1 ∧ (∀q∈e₀.source,b₀≤(e₀ q).1→|w q|≤B₀) ∧
    C30RTod2ActualFinalPositiveFiniteCollarOnItsOwnOriginalLogBook e p w κ speed B₀ ∧
    ∀y:Y₁,C30RTod2PositiveEndLocalRegisteredSameFinalRootAndRawFields H N Qe ch e p act speed κ l w B₀ y
/- All actual finite ends of the limiting section on its very same orbit
space.  The Gaussian or mixed material time, both null units, the signed
metric, its open four-dimensional flight, and the original radius are kept.
The estimate is obtained on the subsequence already giving this specific w. -/
set_option maxRecDepth 8192 in
theorem c30rTod2_the_same_cofinal_compact_roots_of_the_actual_final_section_own_all_its_positive_finite_regular_collars_and_full_signed_physical_fields
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:∀i:edgeComponents R.sectionSet,ℝ→↥i.val→M)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (q₀:C30RBase H)(w:C30RBase H→ℝ)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (phys:∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i))
    (raw:∀x∈H.outside,c30rOriginalF H x<1)(cw:Continuous w)
    (paid:C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF q₀ w)
    (good:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;
      ContMDiff CutModel RModel ∞ w ∧
      ∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)):
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
          ∀i:I,0<κ i→C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe
            (B.ch (some i)) (B.log (some i)) (U i).chart (D i).P (phase i).action (phase i).ang (κ i) (a (some i)) w:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  obtain ⟨ws,law⟩:=good
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,rooms,depth,srcAF,rdAF,tS,tRead,zeroN,man,kp,dom,mc,X,phase,G,tr,own,ins,limits,atOne,zGoods,s,b,c,early,orig,dur,bandOpen,tend,grows,st,u,seq,seqMono,roots,compactBoth,convergence⟩:=paid
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI(i:I):CompactSpace (Y i):=cp i
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI(i:I):IsManifold I₂ ∞ (Y i):=mc i
  let tre:∀j:Idx,Ang j→ℝ×ℝ×ℝ:=fun j=>Option.casesOn (motive:=fun k:Idx=>Ang k→ℝ×ℝ×ℝ) j (fun _=>0) tr
  have sep:Pairwise (Disjoint on (fun j:Idx=>(B.log j).source)):=by
    intro x y neq
    change Disjoint (B.log x).source (B.log y).source
    rw [←rooms x,←rooms y]
    exact C.separate x y neq
  let cut(n:ℕ):=c30rTod2ReadyActualPhaseCut B (c n)
  let d:=fun n=>(st n).X.radius ∘ (Subtype.val:cut n→Q)
  let E(n:ℕ):=ActualFillingDouble (d n)
  let chart(n:ℕ):=(st n).A.closedWrittenDoubleCover.repackNative L
  letI(n:ℕ):ChartedSpace SM (E n):=(chart n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(chart n).sameDoubleIsManifold (d n)
  let A:∀n,ActualSpatialMetricAtlas (E n):=fun n=>(st n).A'
  let F:∀n,C30RTod5ActualSameFillingSharpFamily (A n):=fun n=>(st n).F
  let pin:∀n,OpenPartialHomeomorph Q (E n):=fun n=>(st n).P
  let base(n:ℕ):E n:=pin n q₀
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  have dense:=seqMono.tendsto_atTop
  have boundary(S:Set Q)(sc:IsCompact S):∃B₀:ℝ,∀ᶠ n in atTop,∀p∈S,
      p∈(pin (seq n)).source ∧ |u (seq n) (pin (seq n) p)|≤B₀:=by
    obtain ⟨B₀,hp⟩:=compactBoth S sc
    exact ⟨B₀,dense.eventually hp⟩
  refine ⟨B,a,κ,logs,X,phase,own,?_⟩
  intro i ip
  let j:Idx:=some i
  have pos:=c30rTod6_every_actual_positive_gravity_cap_in_the_original_counted_roster_has_its_own_closed_parameter_height_bound_from_only_the_true_two_page_rim_trace
    R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a j) (κ i) ip (kp i).2 B (logs i).1 (logs i).2.symm (zeroN i) C rooms depth
    (X i) (phase i) (own i) G tre (fun y=>⟨(ins i 1 y).1,(ins i 1 y).2.1,(ins i 1 y).2.2.1⟩) (limits i) 1 zero_lt_one
  obtain ⟨sectors,travel⟩:=c30rTod2_the_original_selected_ordinary_and_both_mixed_caps_supply_their_actual_sector_and_same_original_signed_four_field_writer
    R adm N Qe qa qb qψ P i (D i) (e i) (U i) (J₀ i) (a j) (κ i) ip (kp i).2 B (logs i).1 (logs i).2.symm
    (zeroN i) (phys i) (fun q=>raw _ (N.product (0,q)).property) (X i) (phase i) (own i)
  have target(t:ℝ)(ht:a j<t)(y:Y i):(t,y)∈(B.log j).target:=by
    rw [(logs i).1,(U i).target]
    exact ⟨((U i).deep.le.trans (kp i).2).trans_lt ht,mem_univ _⟩
  have stage:=c30rTod6_the_actual_positive_roots_give_their_signed_final_limit_on_the_preassigned_chart_and_the_same_cap_time_hand_without_an_angular_reselection
    R N Qe i (D i) (a j) κ ip C B target sep raw G tre pos (mc i) (X i) (phase i) travel
  obtain ⟨⟨bd,B₀,bp,hp⟩,allAngles⟩:=stage L p₀ j₀ (fun n=>s (seq n)) (fun n=>s (seq n))
      (fun n=>(bandOpen (seq n)).1.le) (fun n=>⟨le_rfl,(bandOpen (seq n)).2.le⟩)
      (fun n=>b (seq n)) (fun n=>c (seq n)) (fun n=>early (seq n)) (fun n=>orig (seq n)) (fun n=>dur (seq n))
      (fun n=>st (seq n)) ((grows j).comp dense) (fun n=>base (seq n)) (fun n=>u (seq n)) (fun n=>roots (seq n))
      boundary (tend.comp dense) w cw (fun p=>(convergence p).1)
  have localAll(y:Y i):
      C30RTod2PositiveEndLocalRegisteredSameFinalRootAndRawFields H N Qe
        (B.ch (some i)) (B.log (some i)) (D i).P (phase i).action (phase i).ang (κ i) (a j) w B₀ y:=by
    obtain ⟨k,X',g,g₁,O,sign,μ,ν,sameHand,ss,up,vp,inv,phaseEq,atK,ki,kf,realSector,rawFields⟩:=sectors y
    have original:=allAngles y k X' g g₁ O sign μ ν sameHand ss up vp inv phaseEq atK ki realSector
    have limit:=c30rTod6_the_true_signed_finite_unscaled_room_of_the_existing_uncut_section_has_one_complete_punctured_product_on_which_its_original_meridian_is_bounded_and_its_radial_derivative_is_positive
      Qe N (B.log j) k (D i).P X' g (κ i) μ ν sign (k y) w bd B₀ ss hp original
    subst sign
    exact ⟨k,X',g,g₁,O,μ,ν,atK,ki,kf,phaseEq,up,vp,inv,realSector,limit,rawFields⟩
  have actualRooms(y:Y i):∃(k:OpenPartialHomeomorph (Y i) Ω)(X:ST→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens ST)(μ ν:ℝ),
      y∈k.source ∧ C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N (B.log j) k (D i).P X g g₁ W (κ i) μ ν (phase i).ang (a j) (k y) ∧
      C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N (B.log j) k (D i).P X g (κ i) μ ν (phase i).ang (k y) w B₀:=by
    obtain ⟨k,X',g,g₁,W,μ,ν,yK,_,_,_,_,_,_,s,l,_⟩:=localAll y
    exact ⟨k,X',g,g₁,W,μ,ν,yK,s,l⟩
  let y₀:Y i:=Classical.choice (inferInstance:Nonempty (Y i))
  obtain ⟨_,_,_,_,_,σ,_,_,hand,sq,_,_,_,eq,_,_,_,_,_⟩:=sectors y₀
  subst σ
  have cont:Continuous (fun z:ℝ×Y i=>(D i).P.eval z.1 z.2):=by
    rw [←eq]
    change Continuous (fun z:ℝ×Y i=>(phase i).action.eval ((phase i).ang*((phase i).ang*z.1)) z.2)
    exact (phase i).smooth.continuous.comp ((continuous_const.mul (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have collar:=c30rTod2_one_actual_positive_finite_end_of_the_original_uncut_solution_builds_its_own_whole_bounded_material_roof_and_true_cofinal_reflecting_collar
    (Y:=Y i) C j N Qe (B.log j) (D i).P cont (rooms j) (depth j) w raw (κ i) (phase i).ang (a j) bd B₀ bp sq target hp actualRooms ws law
  exact ⟨bd,B₀,bp,sq,(by simpa only [(logs i).1] using hp),collar,localAll⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_cofinal_compact_roots_of_the_actual_final_section_own_all_its_positive_finite_regular_collars_and_full_signed_physical_fields
