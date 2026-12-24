import C30RSeatSpin.OriginalPhysicalTheActualFiniteRimsAndTheSamePositiveGaussSpinBuildTheWholeDoubleAndKeepItsOriginalADMFrameR2
import C30RSeatSpin.OriginalPhysicalTheSameFiniteDoubleReceivesItsWholeMeasuredGaussAndSmoothTestBookWithoutNewFieldsR2

/-! The signed atlas made from the real finite graph rooms, its measured
 manifold, Spin and physical currents are all the same data. The null
 face and whole physical measure and smooth tests are now generated on
 that very atlas. At the unique original harmonic tail the already
 chosen quaternion frame is retained literally. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

universe u v w a j m q
variable {S : Type u} {Ω : Type v} {I : Type w} {J : Type j} {M : Type m} {Q : Type q}
  [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω]
  [Fintype I] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q] [PreconnectedSpace Q] [SecondCountableTopology Q]
  {Z : Set M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 12000000 in
theorem one_actual_finite_Gauss_double_from_its_real_regular_rooms_has_its_own_spin_ADM_frame_smooth_measured_manifold_and_unchanged_original_fields
    (Y : I→Type a) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (orig : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i)) (room : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(orig i x).2.val=(room i x).2.val) (angle : ∀i,Y i)
    (filled : ∀i (z : NativeChain (Y i) 1),nativeDel1 (Y i) z=0→
      ∃ c : NativeChain (Y i) 2,nativeDel2 (Y i) c=z) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a orig
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Pos : Set X := {x|0<s x}
    let po : IsOpen Pos := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    ∀ (bc : Continuous b) (bn : ∀x,0≤b x) (compact : IsCompact {x:S|b x=0})
      [SecondCountableTopology X] (e : Pos≃ₜ Q), letI : Nonempty Pos := ⟨e.symm Classical.ofNonempty⟩
    ∀ (C : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo C)
      (P : RestActualNativeSection C Z) (g : MetricField M) (F₀ : ActualC30RMarkedSpinLift C) (p₀ : Q)
      (L₀ : ActualGenuineWholeTailSpinFrame F₀ (C.chart p₀))
      (K : J→ActualSpinMetricDoubleRoom X) (T : J→(SpaceModel≃L[ℝ](ℝ×E))) (c : J→ℝ)
      {t R : Q→ℝ} {EE ZZ : RestActualSpatialDivergenceField C}
      (W : ActualUnreflectedPhysicalPairedGeometry t R EE ZZ) (W₁ : ActualHorizontalPairedFirstGeometry W),
    let k (i : J) := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing Pos po e (K i).chart
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p,SimplyConnectedSpace (C.chart p).source) →
    (∀p y,y∈(C.chart p).target→C.metric p y=P.nativeForm g p y) →
    (∀p y,y∈(C.chart p).target → o.sign p y*o.sign p y=1) →
    (∀p y,y∈(C.chart p).target→
      F₀.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p (C.chart p p)) (C.metric p y)) →
    (∀p y,y∈(C.chart p).target→∀i j,C.metric p y i j=C.metric p y j i) →
    (∀p y,y∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v) →
    (∀i,ContMDiffOn CutModel NativeSpaceModel ∞ (k i) (k i).source) →
    (∀i,ContMDiffOn NativeSpaceModel CutModel ∞ (k i).symm (k i).target) →
    (∀i y,y∈(k i).target→(K i).gram y=restMassActualNativeSpatialSectionPull (P.lift ∘ (k i).symm) g y) →
    (∀i y,(T i y).1=y 0) →
    (∀i,0<c i) →
    (∀i x,x∈(K i).chart.source→(K i).chart x 0=c i*s x) →
    (∀i,Convex ℝ (K i).chart.target) →
    (∀i y,y∈(K i).chart.target→∀r l,(K i).gram y r l=(K i).gram y l r) →
    (∀i y,y∈(K i).chart.target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic ((K i).gram y) v) →
    (∀x,x∉Pos→ρ x∉Pos→∃i,x∈(K i).chart.source) →
    (∀i x,x∈(K i).chart.source→ρ x∈(K i).chart.source) →
    (∀i x,x∈(K i).chart.source→(K i).chart (ρ x)=actualGraphFaceReflect ((K i).chart x)) →
    (∀i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x) →
    (∀i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      ContDiffAt ℝ ∞ ((K j).chart ∘ (K i).chart.symm) ((K i).chart x)) →
    ∃ (A : ActualSpatialMetricAtlas X) (G : ActualC30RMarkedSpinLift A) (h : X→ℝ)
      (F : ActualC30RMarkedSpinLift C) (L' : ActualGenuineWholeTailSpinFrame F (C.chart p₀))
      (hp : ∀p : Pos,A.chart p.val=actualSpinOriginalChartInThePositiveHalf Pos po e C p)
      (hm : ∀p : Pos,A.metric p.val=C.metric (e p)),
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
    letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
    let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
    let R₀ := fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C hp hm EE
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C hp hm ZZ
    let Neg : Set X := {x|s x<0}
    ∃ (_part : ActualSpinBorelPartition A) (smooth : IsManifold CutModel ∞ X),
    letI : IsManifold CutModel ∞ X := smooth
    ∃ (G' : ActualUnreflectedPhysicalPairedGeometry (t₀∘Subtype.val) (R₀∘Subtype.val) E' Z')
      (G₁' : ActualHorizontalPairedFirstGeometry G'),
    ActualNativeSpatialIsometry A ρ ∧ L'.Q=L₀.Q ∧ F.lift=F₀.lift ∧
    (∀p y,y∈(C.chart p).target→F.coframe p y=F₀.coframe p y) ∧
    (∀p : Pos,G.coframe p.val=F.coframe (e p)) ∧
    (∀p : Pos,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
       (actualSpinOriginalChartInThePositiveHalf Pos po e C p) ∧ A.metric (ρ p.val)=C.metric (e p)) ∧
    (∀p,h p=1 ∨ h p= -1) ∧
    (∀p y,G.coframe p y=actualPhysicalOrientedSpinCoframe (h p) (A.metric p y)) ∧
    (∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) ∧
    (∀p y,y∈(A.chart p).target→(∀i j,A.metric p y i j=A.metric p y j i) ∧
       ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) ∧
    (∀x,x∉Pos→ρ x∉Pos→∃i,x∈(K i).chart.source ∧ A.chart x=(K i).chart ∧ A.metric x=(K i).gram) ∧
    (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source) ∧
    (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) ∧
    (∀f : X→ℝ,ContMDiff CutModel RModel ∞ f → restActualSpatialWrittenSmooth A f) ∧
    A.volume {x|x∉Pos ∧ ρ x∉Pos}=0 ∧ IsPreconnected Pos ∧
    A.volume.restrict Pos + A.volume.restrict Neg=A.volume ∧
    MeasurePreserving ρ (A.volume.restrict Pos) (A.volume.restrict Neg) ∧
    MeasurePreserving e (A.restrictOpen Pos po).volume C.volume ∧
    (∀x∉Pos,t₀ x=0) ∧ (∀x,R₀ (ρ x)=R₀ x) ∧ (∀p : Pos,R₀ p.val=R (e p)) ∧
    (∀p,G'.S p=W.S (e p) ∧ G'.sigma p=W.sigma (e p) ∧ G'.fE p=W.fE (e p) ∧
       G'.X p=W.X (e p) ∧ G'.db p=W.db (e p) ∧ G'.b p=W.b (e p) ∧ G₁'.K p=W₁.K (e p)) := by
  classical
  intro b X s ρ Pos po bc bn compact Xcount e
  letI : Nonempty Pos := ⟨e.symm Classical.ofNonempty⟩
  intro C o P g F₀ p₀ L₀ K T c t R EE ZZ W W₁ k cf cb cSC cGram unit oldMark csym cpos
    kf kb kGram axis cp read cv ksym kpos covers keeps flip parity smooth
  obtain ⟨A,G,h,F,L',iso,adm,lift,exactPositive,hp₀,hn,hunit,hmark,diff,ab,seam⟩ :=
    the_same_actual_finite_graph_rooms_and_positive_Gauss_book_construct_the_whole_measured_spatial_atlas_Spin_and_literal_original_ADM_frame
      Y U uo L a ap small sep orig room radius angle filled (inferInstance : Nonempty Pos) e C o P g F₀ p₀ L₀ K T c
      cf cb cSC cGram unit oldMark csym cpos kf kb kGram axis cp read cv ksym kpos covers keeps flip parity smooth
  let hp (p : Pos) := (hp₀ p).1
  let hm (p : Pos) := (hp₀ p).2.1
  have tr (p q x:X) (xp:x∈(A.chart p).source) (xq:x∈(A.chart q).source) :
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x) := by
    let y := A.chart p x
    have hy : y∈(A.chart p).target := (A.chart p).map_source xp
    have e : (A.chart p).symm y=x := (A.chart p).left_inv xp
    have dst : (A.chart p).symm y∈(A.chart q).source := e.symm ▸ xq
    have cy : ContinuousAt (A.chart p).symm y :=
      (A.chart p).symm.continuousOn.continuousAt ((A.chart p).open_target.mem_nhds hy)
    have overlap : (A.spinOverlap p q : Set SpaceModel) ∈ 𝓝 y := by
      change ((A.chart p).target ∩ (A.chart p).symm ⁻¹' (A.chart q).source)∈𝓝 y
      exact inter_mem ((A.chart p).open_target.mem_nhds hy) (cy.preimage_mem_nhds ((A.chart q).open_source.mem_nhds dst))
    exact (diff p q).contDiffAt overlap
  have refl (p : {x:X|s x=0}) (x:X) (hx:x∈(A.chart p.val).source) :
      A.chart p.val (ρ x)=actualGraphFaceReflect (A.chart p.val x) := by
    have h₀ : s p.val=0 := p.property
    have h₁ : p.val∉Pos := by change ¬0<s p.val; rw [h₀]; exact lt_irrefl _
    have h₂ : ρ p.val∉Pos := by change ¬0< -(s p.val); rw [h₀,neg_zero]; exact lt_irrefl _
    obtain ⟨i,_,eq,_⟩ := seam p.val h₁ h₂
    rw [eq] at hx ⊢
    exact flip i x hx
  have sy (p : X) (y : SpaceModel) (hy:y∈(A.chart p).target) :
      (A.metric p y).transpose=A.metric p y := by
    ext i j
    exact (ab p y hy).1 j i
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
  letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
  obtain ⟨⟨part⟩,man,fw,bw,tests,nul,vo,dis,vi,pre,dense,split,mirror,volume,zoff,rv,rs,G',G₁',same⟩ :=
    the_same_actual_finite_double_and_its_one_original_Gauss_book_supply_all_measured_halves_scalar_rows_and_smooth_test_inputs
      bc bn compact e A C hp hm iso tr sy (fun p y hy=>(ab p y hy).2) refl W W₁
  letI : IsManifold CutModel ∞ X := man
  have sameNull : {x:X|x∉Pos ∧ ρ x∉Pos}={x:X|s x=0} := by
    ext x
    change (¬0<s x ∧ ¬0< -(s x))↔s x=0
    constructor
    · rintro ⟨c,d⟩
      have a := le_of_not_gt c
      have b := le_of_not_gt d
      linarith only [a,b]
    · intro hx
      simp [hx]
  exact ⟨A,G,h,F,L',hp,hm,part,man,G',G₁',iso,adm,lift,exactPositive,fun p=>(hp₀ p).2.2,
    hn,hunit,hmark,diff,ab,seam,fw,bw,tests,sameNull.symm ▸ nul,pre,split,mirror,volume,zoff,rv,rs,same⟩

#print axioms one_actual_finite_Gauss_double_from_its_real_regular_rooms_has_its_own_spin_ADM_frame_smooth_measured_manifold_and_unchanged_original_fields
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
