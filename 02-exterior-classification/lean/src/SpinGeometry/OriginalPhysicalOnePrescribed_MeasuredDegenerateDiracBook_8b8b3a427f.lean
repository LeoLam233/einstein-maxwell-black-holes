import C30RSeatSpin.OriginalPhysicalOneTrueDegenerateAlphaCollarAndItsFinalGaussSectionPayAllInnerDiracEndEstimatesInTheSamePhysicalBook
import C30RSeatSpin.OriginalPhysicalTheSameFinalGaussSectionAndItsTruePositiveCylinderLimitGiveUniformWholeEndVolumeAndInverseBoundsR3
import C30RSeatSpin.OriginalPhysicalOneFiniteFamilyOfActualAngularWindowsCoversEveryUnitSlabOfTheSameNormalizedDegenerateEndR4

/-! One physical choice of working angular neighborhoods is used for the
entire inner Dirac book. Choose the covering cut and a strictly larger
compact buffer inside each given genuine angular room. Its calendar is
the exact original log-and-angle chart, and the very same compact
windows then pay the actual measure, inverse metric, paired currents,
Spin gradient and intrinsic scalar. -/

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric MeasureTheory Tod4 RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)

variable {Q C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C] [CompactSpace C]

private theorem the_buffered_native_angular_chart_and_its_true_inverse_are_smooth (p : C) :
    ContMDiffOn PC PC ∞ (chartAt E p) (chartAt E p).source ∧
    ContMDiffOn PC PC ∞ (chartAt E p).symm (chartAt E p).target := by
  exact ⟨contMDiffOn_chart (I:=PC) (n:=∞) (x:=p),
    contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=p)⟩

theorem one_finite_family_of_native_angular_windows_with_buffers_in_the_prescribed_physical_rooms_covers_each_whole_original_unit_slab
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ)
    (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel (RModel.prod PC) ∞ k k.source)
    (ki : ContMDiffOn (RModel.prod PC) CutModel ∞ k.symm k.target)
    (U : C→Set E) (Uo : ∀i,IsOpen (U i)) (center : ∀i,chartAt E i i∈U i) :
    ∃ (P : Finset C) (K Kplus : ↥P→Set E),
      (∀ i,IsCompact (K i) ∧ K i⊆(chartAt E i.val).target ∧
        IsCompact (Kplus i) ∧ K i⊆interior (Kplus i) ∧ Kplus i⊆(chartAt E i.val).target∩U i.val) ∧
      ∀s>b,∃ e : ↥P→OpenPartialHomeomorph Q SpaceModel,
        let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
        (∀i,(e i).source={q | q∈k.source ∧ (k q).2∈(chartAt E i.val).source} ∧
          ContMDiffOn CutModel CutModel ∞ (e i) (e i).source ∧
          ContMDiffOn CutModel CutModel ∞ (e i).symm (e i).target ∧
          IsCompact (W i) ∧ MeasurableSet (W i) ∧ W i⊆(e i).target ∧
          (∀y∈(e i).target,k ((e i).symm y)=(s-Real.log (y 0),(chartAt E i.val).symm (originalCylinderAxisCL y).2) ∧
            (k ((e i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
          ∀y∈W i,(restMassInnerAxialProductEquiv y).2∈K i ∧ Real.exp (-1)≤y 0 ∧ y 0≤1 ∧
            k ((e i).symm y)=(s-Real.log (y 0),(chartAt E i.val).symm (originalCylinderAxisCL y).2) ∧
            (k ((e i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
        (∀q∈k.source,(k q).1∈Icc s (s+1)→∃i,q∈(e i).source ∧ e i q∈W i) := by
  classical
  let χ : C→OpenPartialHomeomorph C E := chartAt E
  have cent (p : C) : p∈(χ p).source := mem_chart_source _ _
  choose δ dp win using (fun p : C=>
    Metric.isOpen_iff.mp ((χ p).open_target.inter (Uo p)) (χ p p) ⟨(χ p).map_source (cent p),center p⟩)
  let V : C→Set C := fun p=>(χ p).source∩(χ p) ⁻¹' ball (χ p p) (δ p/4)
  have vo (p : C) : IsOpen (V p) :=
    (χ p).continuousOn.isOpen_inter_preimage (χ p).open_source isOpen_ball
  have vc : (univ:Set C)⊆⋃p,V p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,cent p,mem_ball_self (div_pos (dp p) (by norm_num))⟩
  obtain ⟨P,cover⟩ := isCompact_univ.elim_finite_subcover V vo vc
  let K : ↥P→Set E := fun i=>closedBall (χ i.val i.val) (δ i.val/4)
  let Kplus : ↥P→Set E := fun i=>closedBall (χ i.val i.val) (δ i.val/2)
  have compact (i : ↥P) : IsCompact (K i) := isCompact_closedBall _ _
  have compactPlus (i : ↥P) : IsCompact (Kplus i) := isCompact_closedBall _ _
  have physical (i : ↥P) : Kplus i⊆(χ i.val).target∩U i.val := by
    intro z hz
    exact win i.val (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self (dp i.val))))
  have buffer (i : ↥P) : K i⊆interior (Kplus i) := by
    have inner : K i⊆ball (χ i.val i.val) (δ i.val/2) := by
      intro z hz
      exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith only [dp i.val]))
    exact inner.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  have inTarget (i : ↥P) : K i⊆(χ i.val).target :=
    (buffer i).trans (interior_subset.trans ((physical i).trans inter_subset_left))
  refine ⟨P,K,Kplus,fun i=>⟨compact i,inTarget i,compactPlus i,buffer i,physical i⟩,?_⟩
  intro s hs
  choose e eS eT ef ei write read unit using (fun i : ↥P =>
    the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
      k (χ i.val) b s kt kf ki (the_buffered_native_angular_chart_and_its_true_inverse_are_smooth i.val).1
      (the_buffered_native_angular_chart_and_its_true_inverse_are_smooth i.val).2)
  let L := originalCylinderAxisCL
  let V₀ := fun i=>Icc (Real.exp (-1)) 1×ˢK i
  let W := fun i=>L ⁻¹' V₀ i
  have Wtarget (i : ↥P) : W i⊆(e i).target := by
    intro y hy
    rw [eT i]
    change L y∈Ioo 0 (Real.exp (s-b))×ˢ(χ i.val).target
    refine ⟨⟨(Real.exp_pos (-1)).trans_le hy.1.1,hy.1.2.trans_lt ?_⟩,inTarget i hy.2⟩
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (sub_pos.mpr hs)
  have wc (i : ↥P) : IsCompact (W i) := by
    have J : (L.symm : ℝ×E→SpaceModel) '' (V₀ i)=W i := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        change L (L.symm y)∈V₀ i
        rwa [L.apply_symm_apply]
      · intro hz
        exact ⟨L z,hz,L.symm_apply_apply z⟩
    rw [←J]
    exact (isCompact_Icc.prod (compact i)).image L.symm.continuous
  have Lmeasure := the_actual_cylinder_columns_are_the_same_as_the_original_measured_radial_and_angular_axes.1
  refine ⟨e,?_⟩
  change (∀i,_ ∧ _ ∧ _ ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧ W i⊆(e i).target ∧ _ ∧ _) ∧ _
  constructor
  · intro i
    refine ⟨eS i,ef i,ei i,wc i,(wc i).isClosed.measurableSet,Wtarget i,read i,?_⟩
    intro y hy
    have R := read i y (Wtarget i hy)
    have hyK : (L y).2∈K i := hy.2
    rw [show (L:SpaceModel→ℝ×E)=restMassInnerAxialProductEquiv from Lmeasure] at hyK
    exact ⟨hyK,hy.1.1,hy.1.2,R.1,R.2⟩
  · intro q hq hS
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover (mem_univ (k q).2))
    obtain ⟨hP,hV⟩ := mem_iUnion.mp hp
    let i : ↥P := ⟨p,hP⟩
    have ke : q∈(e i).source := by
      rw [eS i]
      exact ⟨hq,hV.1⟩
    refine ⟨i,ke,?_⟩
    change L (e i q)∈V₀ i
    refine ⟨(unit i q ke).mp hS,?_⟩
    rw [write i q ke]
    exact ball_subset_closedBall hV.2
end
end EMClassification.Tod3.C30RSeatFlux


namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix MeasureTheory Tod4 SpinClifford RestHarmonic
open StationaryRicci ChartCovariance Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)
local notation "KM" => RModel.prod PC
variable {Q M C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [IsManifold CutModel ∞ Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C] [CompactSpace C]
  {D : Set M}

theorem the_same_actual_prescribed_buffered_alpha_collar_supplies_its_measure_and_inverse_metric_with_its_full_native_calendar
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A D) (g : MetricField M)
    (cF : ∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (gram : ∀p y,y∈(A.chart p).target→A.metric p y=P.nativeForm g p y)
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel KM ∞ k k.source) (ki : ContMDiffOn KM CutModel ∞ k.symm k.target)
    (U : C→Set E) (Uo : ∀i,IsOpen (U i)) (center : ∀i,chartAt E i i∈U i) :
    ∃ (I : Finset C) (K Kplus : ↥I→Set E) (e : ℝ→↥I→OpenPartialHomeomorph Q SpaceModel),
      let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
      let h := fun s i=>restMassActualNativeSpatialSectionPull (P.lift ∘ (e s i).symm) g
      (∀i,IsCompact (W i) ∧ IsCompact (K i)) ∧
      (∀i,IsCompact (Kplus i) ∧ K i⊆interior (Kplus i) ∧ Kplus i⊆(chartAt E i.val).target∩U i.val) ∧
      (∀s>b,
        (∀i,(e s i).source={q | q∈k.source ∧ (k q).2∈(chartAt E i.val).source} ∧
          ContMDiffOn CutModel CutModel ∞ (e s i) (e s i).source ∧
          ContMDiffOn CutModel CutModel ∞ (e s i).symm (e s i).target ∧ W i⊆(e s i).target ∧
          (∀y∈(e s i).target,(k ((e s i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
          (∀y∈(e s i).target,k ((e s i).symm y)=(s-Real.log (y 0),(chartAt E i.val).symm (originalCylinderAxisCL y).2))) ∧
        (∀q∈k.source,(k q).1∈Icc s (s+1)→∃i,q∈(e s i).source ∧ e s i q∈W i)) ∧
      ∀ g₀ : ↥I→SpatialCov2,
        (∀i,ContinuousOn (g₀ i) (W i)) →
        (∀i,∀z∈W i,0<(g₀ i z).det) →
        (∀i,TendstoUniformlyOn (fun s:ℝ=>h s i) (g₀ i) atTop (W i)) →
        ∃ V B R : ℝ,0≤V ∧ 0<B ∧ b<R ∧
          ∀s≥R,A.volume {q | q∈k.source ∧ (k q).1∈Icc s (s+1)}≤ENNReal.ofReal V ∧
            ∀i,∀z∈W i,0<(h s i z).det ∧ (∀a c,|h s i z a c|≤B ∧ |(h s i z)⁻¹ a c|≤B) := by
  classical
  obtain ⟨I,K,Kplus,K₁,full⟩ :=
    one_finite_family_of_native_angular_windows_with_buffers_in_the_prescribed_physical_rooms_covers_each_whole_original_unit_slab
      k b kt kf ki U Uo center
  let W := fun i : ↥I=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
  have first : b<b+1 := by linarith
  let e (s : ℝ) : ↥I→OpenPartialHomeomorph Q SpaceModel :=
    if hs:b<s then (full s hs).choose else (full (b+1) first).choose
  have chosen (s : ℝ) (hs:b<s) : e s=(full s hs).choose := dite_eq_left hs
  let h := fun s i=>restMassActualNativeSpatialSectionPull (P.lift ∘ (e s i).symm) g
  have Wc (i : ↥I) : IsCompact (W i) := ((full (b+1) first).choose_spec.1 i).2.2.2.1
  refine ⟨I,K,Kplus,e,fun i=>⟨Wc i,(K₁ i).1⟩,fun i=>(K₁ i).2.2,?_,?_⟩
  · intro s hs
    rw [chosen s hs]
    have book := (full s hs).choose_spec
    refine ⟨?_,book.2⟩
    intro i
    have spec := book.1 i
    exact ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.2.2.1,
      (fun y hy=>(spec.2.2.2.2.2.2.1 y hy).2),
      fun y hy=>(spec.2.2.2.2.2.2.1 y hy).1⟩
  · intro g₀ c₀ p₀ L
    choose J d Jp dp caps using (fun i : ↥I=>
      the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
        (W i) (Wc i) atTop (fun s:ℝ=>h s i) (g₀ i) (c₀ i) (p₀ i) (L i))
    have combined := Filter.eventually_all.2 caps
    obtain ⟨T,late⟩ := eventually_atTop.mp combined
    let R := max T (b+1)
    have Rb : b<R := first.trans_le (le_max_right _ _)
    let B := 1+∑i : ↥I,J i
    have Bp : 0<B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(Jp i).le))
    have Jle (i : ↥I) : J i≤B :=
      (Finset.single_le_sum (f:=J) (fun j _=>(Jp j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    let G := ∑i : ↥I,Real.sqrt (6*(J i)^3)
    have Gle (i : ↥I) : Real.sqrt (6*(J i)^3)≤G :=
      Finset.single_le_sum (f:=fun j=>Real.sqrt (6*(J j)^3)) (fun j _=>Real.sqrt_nonneg _) (Finset.mem_univ i)
    let μ : Measure E := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let V := (∑i : ↥I,ENNReal.ofReal G*ENNReal.ofReal (1-Real.exp (-1))*μ (K i)).toReal
    refine ⟨V,B,R,ENNReal.toReal_nonneg,Bp,Rb,?_⟩
    intro s hs
    have sb : b<s := Rb.trans_le hs
    have st : T≤s := (le_max_left _ _).trans hs
    have spec := (full s sb).choose_spec
    rw [←chosen s sb] at spec
    let Wsub := {q : Q | q∈k.source ∧ (k q).1∈Icc s (s+1)}
    have book (i : ↥I) (p x : Q) (hx : x∈(e s i).source∩(A.chart p).source) :
        DifferentiableAt ℝ (A.chart p ∘ (e s i).symm) (e s i x) ∧
        h s i (e s i x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (e s i).symm) (e s i x) := by
      obtain ⟨S,H,_⟩ := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
        P (e s i) p x hx.1 hx.2 (spec.1 i).2.2.1 (cF p)
      refine ⟨S.differentiableAt (by simp),?_⟩
      have H₀ := H g
      let c := A.chart p
      let z := e s i x
      let F := c ∘ (e s i).symm
      let L := actualSpatialTransferMatrix (fderiv ℝ F z)
      have same : F z=c x := congrArg (c:Q→SpaceModel) ((e s i).left_inv hx.1)
      change h s i z=L.transpose*P.nativeForm g p (c x)*L at H₀
      change h s i z=L.transpose*A.metric p (F z)*L
      rw [same,gram p (c x) (c.map_source hx.2)]
      exact H₀
    have cap (i : ↥I) (z : SpaceModel) (hz : z∈W i) : actualHorizontalChartDensity (h s i) z≤G :=
      (late s st i z hz).2.2.trans (Gle i)
    have volume := (the_original_Gauss_volume_of_the_actual_unit_log_slab_is_paid_by_its_finitely_many_genuine_scaled_end_rooms
      A (fun q=>(k q).1) Wsub s (fun _ hq=>hq.2) (e s) (fun _=>Classical.choice (inferInstance:Nonempty Q))
      (h s) (fun i p x hx=>(book i p x hx).1) (fun i p x hx=>(book i p x hx).2)
      W (fun i=>(spec.1 i).2.2.2.2.1) (fun i=>(spec.1 i).2.2.2.2.2.1) K (fun i=>(K₁ i).1)
      (fun i z hz=>((spec.1 i).2.2.2.2.2.2.2 z hz).1)
      (fun i z hz=>(Real.exp_pos _).trans_le ((spec.1 i).2.2.2.2.2.2.2 z hz).2.1)
      (fun i z hz=>((spec.1 i).2.2.2.2.2.2.2 z hz).2.2.2.2)
      (fun q hq=>spec.2 q hq.1 hq.2) G cap).2
    exact ⟨volume,fun i z hz=>⟨(dp i).trans_le (late s st i z hz).1,
      fun a c=>⟨((late s st i z hz).2.1 a c).1.trans (Jle i),
        ((late s st i z hz).2.1 a c).2.trans (Jle i)⟩⟩⟩
end
end EMClassification.Tod3.C30RSeatFlux


namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Matrix
open Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance Recovery PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

local notation "E₂" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E₂)
local notation "KM" => RModel.prod PC
variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace E₂ C] [IsManifold PC ∞ C] [CompactSpace C]
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_prescribed_physical_room_family_and_its_actual_degenerate_alpha_collar_supply_all_five_native_Dirac_prices
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A H.outside)
    (F : ActualC30RMarkedSpinLift A) (E Z : RestActualSpatialDivergenceField A)
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (U : C→Set E₂) (Uo : ∀i,IsOpen (U i)) (center : ∀i,chartAt E₂ i i∈U i) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ phase
    let B : MetricField M := fun x=>(pair x).2
    let Ω : MetricField M := fun x=>(pair x).1
    let a : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (D.a⁻¹ • H.T x)
    let d := fun q=>(k q).1
    P.lift=(fun q=>(σ q).val) →
    (∀p y,A.metric p y=knActualOriginalSectionIntrinsicMetric A (fun q=>(σ q).val) g p y) →
    (∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) →
    (∀p y,y∈(A.chart p).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w) →
    (∀p y i,E.vector p y i=
      restMassActualNativeSectionPointSign H D.orientation (P.lift ∘ (A.chart p).symm) y*
      restActualSpatialCyclicDensity (P.nativeForm B p y) i/actualHorizontalChartDensity (A.metric p) y) →
    Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω a →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ContMDiffOn CutModel KM ∞ k k.source → ContMDiffOn KM CutModel ∞ k.symm k.target →
    ∃ (I : Finset C) (K Kplus : ↥I→Set E₂) (e : ℝ→↥I→OpenPartialHomeomorph Q SpaceModel),
      let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
      let s₀ := fun s i=>P.lift ∘ (e s i).symm
      let h := fun s i=>restMassActualNativeSpatialSectionPull (s₀ s i) g
      (∀ i,IsCompact (W i) ∧ IsCompact (K i)) ∧
      (∀i,IsCompact (Kplus i) ∧ K i⊆interior (Kplus i) ∧ Kplus i⊆(chartAt E₂ i.val).target∩U i.val) ∧
      (∀s>b,∀i,(e s i).source={q | q∈k.source ∧ (k q).2∈(chartAt E₂ i.val).source} ∧
        ContMDiffOn CutModel CutModel ∞ (e s i) (e s i).source ∧
        ContMDiffOn CutModel CutModel ∞ (e s i).symm (e s i).target ∧ W i⊆(e s i).target ∧
        (∀y∈(e s i).target,(k ((e s i).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
        (∀y∈(e s i).target,k ((e s i).symm y)=(s-Real.log (y 0),(chartAt E₂ i.val).symm (originalCylinderAxisCL y).2))) ∧
      ∀g₀ : ↥I→SpatialCov2,
        (∀i,ContinuousOn (g₀ i) (W i)) → (∀i,∀y∈W i,0<(g₀ i y).det) →
        (∀i,TendstoUniformlyOn (fun s:ℝ=>h s i) (g₀ i) atTop (W i)) →
        ∀ (T L : ℝ),0≤L →
          (∀s≥T,∀i,∀y∈W i,
            (∀j l,|restMassActualNativeSpatialSectionPull (s₀ s i) B y j l|≤L ∧
              |restMassActualNativeSpatialSectionPull (s₀ s i) Ω y j l|≤L) ∧
            (∀j,|a (s₀ s i y) (mfderiv NativeSpaceModel STModel (s₀ s i) y (endUnitAxis j))|≤L) ∧
            |actualNativeFullScalarCurvature (h s i) y|≤L) →
          ∃ (V U J₁ J₂ R : ℝ),0≤V ∧ b<R ∧
            (∀s≥R,A.volume {q | q∈k.source ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
            ∀q∈k.source,R≤d q→
              let w := F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q)
              SpinClifford.dot w w≤U ∧ |E.pairing d q|≤J₁ ∧ |Z.pairing d q|≤J₂ ∧
                |actualNativeFullScalarCurvature (A.metric q) (A.chart q q)|≤L := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro g pair B Ω a d lift written sym pos eR zR cF cI kF kI
  have gram (p : Q) (y : SpaceModel) : A.metric p y=P.nativeForm g p y := by
    rw [written]
    unfold RestActualNativeSection.nativeForm
    rw [lift]
    rfl
  obtain ⟨I,K,Kplus,e,compact,buffer,calendar,volume⟩ :=
    the_same_actual_prescribed_buffered_alpha_collar_supplies_its_measure_and_inverse_metric_with_its_full_native_calendar
      A P g cF (fun p y _=>gram p y) k b kt kF kI U Uo center
  let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
  let s₀ := fun s i=>P.lift ∘ (e s i).symm
  let h := fun s i=>restMassActualNativeSpatialSectionPull (s₀ s i) g
  refine ⟨I,K,Kplus,e,compact,buffer,(fun s hs=>(calendar s hs).1),?_⟩
  intro g₀ gC gP gL T L Ln price
  obtain ⟨V,J,R,Vn,Jp,Rb,est⟩ := volume g₀ gC gP gL
  let R₀ := max T R
  let n := Real.exp (-1)
  refine ⟨V,9*J*(n⁻¹)^2,3*n⁻¹*(L/Real.sqrt ((6*J^3)⁻¹)),
    3*n⁻¹*(27*J^2*L*L),R₀,Vn,Rb.trans_le (le_max_right _ _),
    fun s hs=>(est s ((le_max_right _ _).trans hs)).1,?_⟩
  intro q hq dq
  let s := d q
  have Rs : R≤s := (le_max_right _ _).trans dq
  have Ts : T≤s := (le_max_left _ _).trans dq
  have bs : b<s := Rb.trans_le Rs
  obtain ⟨i,qe,zW⟩ := (calendar s bs).2 q hq ⟨le_rfl,by dsimp only [s,d];linarith⟩
  let c := e s i
  let y := c q
  have Ye : y∈c.target := c.map_source qe
  have pn : 0<n := Real.exp_pos _
  have az : n≤y 0 := zW.1.1
  have eS := (calendar s bs).1 i
  have vr := (est s Rs).2 i y zW
  have ep : 0<Real.exp (-s) := Real.exp_pos _
  have qlog : EqOn (d ∘ c.symm) (fun y=>-Real.log (Real.exp (-s)*y 0)) c.target :=
    fun y hy=>eS.2.2.2.2.1 y hy
  let p := A.chart q
  have pp := A.memSource q
  have dAt : DifferentiableAt ℝ (d ∘ p.symm) (p q) := by
    have pj : ContMDiff KM RModel ∞ (Prod.fst:ℝ×C→ℝ) := contMDiff_fst
    have dsm : ContMDiffOn CutModel RModel ∞ d k.source := pj.comp_contMDiffOn kF
    have df : ContMDiffAt CutModel RModel ∞ d (p.symm (p q)) := by
      rw [p.left_inv pp];exact dsm.contMDiffAt (k.open_source.mem_nhds hq)
    have dr := (cI q).contMDiffAt (p.open_target.mem_nhds (p.map_source pp))
    exact (contMDiffAt_iff_contDiffAt.mp (df.comp (p q) dr)).differentiableAt (by simp)
  have detEvery := (the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
    P g c q eS.2.1 eS.2.2.1 (cF q) (cI q) (fun y _=>gram q y) (sym q) (pos q)).1
  obtain ⟨rC,cov,_⟩ := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
    P c q q qe pp eS.2.2.1 (cF q)
  have gramTrue := cov g
  rw [←gram q (p q)] at gramTrue
  have grad := the_actual_spin_gradient_of_the_same_log_depth_is_bounded_by_the_true_scaled_inverse_metric_on_each_genuine_end_chart
    F c q qe d dAt (rC.differentiableAt (by simp)) (h s i y) vr.1 J Jp.le
    (fun j l=>(vr.2 j l).2) c.target c.open_target Ye (Real.exp (-s)) n ep pn az qlog gramTrue
  have ob := price s Ts i y zW
  obtain ⟨eb,zb,_,curv⟩ :=
    the_actual_final_section_scaled_end_bounds_its_own_physical_Gauss_current_pairings_and_its_exact_full_intrinsic_scalar
      D σ phase A P E Z c q qe d c.target c.open_target Ye (Real.exp (-s)) n ep pn az qlog
      J J L L L L Jp.le Jp lift (written q) (eR q) zR (cF q) eS.2.2.1 dAt (sym q) (pos q)
      (fun y hy=>(detEvery y hy).2) (fun j l=>(vr.2 j l).1) (fun j l=>(vr.2 j l).2)
      (fun j l=>(ob.1 j l).1) (fun j l=>(ob.1 j l).2) ob.2.1 ob.2.2
  exact ⟨grad,eb,zb,curv⟩
end
end EMClassification.Tod3.C30RSeatFlux


#print axioms EMClassification.Tod3.C30RSeatFlux.one_finite_family_of_native_angular_windows_with_buffers_in_the_prescribed_physical_rooms_covers_each_whole_original_unit_slab
#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_actual_prescribed_buffered_alpha_collar_supplies_its_measure_and_inverse_metric_with_its_full_native_calendar
#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_prescribed_physical_room_family_and_its_actual_degenerate_alpha_collar_supply_all_five_native_Dirac_prices
