import C30RTod5TheSameActualOldFilledCausalPathsPayItsEntireMaximalShiftR5
import C30RTod5TheActualOldMaximalHeightIsTheSamePositiveParameterSeedOnEveryOriginalFilledChartR2
import C30RTod5OneTrueSharpFillingAtOneProducesItsIdenticalOldADMHomotopyR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [PseudoMetricSpace B] [ChartedSpace SpaceModel B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The actual marked outer radial line is itself a line in the finite
material band that covers both pages. This is the flat end, where the
angular action on this line is trivial. The finite-band path estimate
therefore goes between its own two identical marked rim points, without
an independently written bridge curve or continuity hypotheses for it. -/
theorem C30RLead14FilledPhysicalBand.actual_unrotated_marked_line_produces_both_real_outer_crossings
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    {Y : Type*} (E : C30RLead14FilledPhysicalBand A h Z Y) (p : Y)
    (unrotated : ∀ θ r,E.point p (θ,r)=E.point p (0,r)) :
    let x₀ := E.point p (0,0)
    let x₁ := E.point p (0,1)
    ∃ k>0,actualFillingOriginalSplitPiece A h Z 1 (0,x₀) (k,x₁) ∧
      actualFillingOriginalSplitPiece A h Z 1 (0,x₁) (k,x₀) := by
  intro x₀ x₁
  let k := 1+2*E.M/E.δ
  obtain ⟨k0,P⟩ := c30rLead14_radius_dependent_shift_uses_the_same_scale_invariant_clock_for_all_rays
    A h Z (E.point p) (E.room p) (E.room p).isOpen (E.domain p) (E.smooth p)
    E.speed E.speedC E.δ E.M E.δ0 E.M0 (E.truePrices p)
  have h₀ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨a,forward⟩ := P 0 1 h₀ h₁
  obtain ⟨b,back⟩ := P 1 0 h₁ h₀
  refine ⟨k,k0,?_,?_⟩
  · simpa only [zero_add,unrotated a 1] using (forward 0 0).1
  · simpa only [zero_add,unrotated b 0] using (back 0 0).1

/-- The common compact original causal tube is chosen once. On each
true sufficiently late filling, the same finite material bands include
an unrotated outer line between the two copies of the fixed far orbit.
With those exact data the full old shift homotopy, and in particular its
real normalized old maximal graph, require no separate bridge input. -/
theorem c30rTod5_the_identical_original_outer_radial_band_pays_the_whole_filled_old_shift_and_the_same_maximal_seed
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) {I : Type*} [Fintype I] (Y : I→Type*) :
    ∃ (a b : ℝ) (L : Set M),IsCompact L ∧ L⊆H.outside ∧
      ∀ (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
        (F : C30RTod5ActualSameFillingSharpFamily A)
        (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
        (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
        (time : ∀ p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
        (lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ u v,actualFillingPair4 (F.G 1 p y) u v=graphMinkowskiPair (J u) (J v))
        (x₀ x₁ : B),
      ∃ D : ActualFillingNativeADMAtlas A,
        (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y) ∧
        let α := c30rTod5ActualIntrinsicOldADMLapse A D
        let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
        let Z := c30rTod5ActualIntrinsicOldADMShift A D
        ∀ (P₀ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₀)
          (P₁ : C30RLead14RetainedPhysicalCopy H z a b L K α h Z x₁)
          (bands : ∀ i,C30RLead14FilledPhysicalBand α h Z (Y i)),
          (∃ (i : I) (p : Y i), (bands i).point p (0,0)=x₀ ∧ (bands i).point p (0,1)=x₁ ∧
            ∀ θ r,(bands i).point p (θ,r)=(bands i).point p (0,r)) →
          let J := ((fun q : H.outside=>P₀.q q.val) '' K)∪((fun q : H.outside=>P₁.q q.val) '' K)
          (∀ (i : I) (p : Y i) (θ : ℝ),(bands i).point p (θ,0)∈J) →
          (∀ y,y∈J ∨ ∃ (i : I) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ (bands i).point p (θ,r)=y) →
          (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s) ∧
          ∃ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ 1 u := by
  obtain ⟨a,b,L,LC,LU,orig⟩ :=
    c30rLead14_original_input_chooses_the_retained_copy_core_path_tube (B:=B) H z hz K KC
  refine ⟨a,b,L,LC,LU,?_⟩
  intro A inst F he hq time lor x₀ x₁
  letI : IsFiniteMeasure A.volume := inst
  obtain ⟨D,_,same,temporal,cross,frames⟩ :=
    c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
      A F time lor
  refine ⟨D,same,?_⟩
  intro α h Z P₀ P₁ bands outer J attached cover
  obtain ⟨i,y,y₀,y₁,rot⟩ := outer
  obtain ⟨k,kp,enter,leave⟩ :=
    (bands i).actual_unrotated_marked_line_produces_both_real_outer_crossings α h Z y rot
  rw [y₀,y₁] at enter leave
  obtain ⟨C₀,p₀,core₀⟩ := orig α h Z P₀.τ P₀.q x₀ P₀.τC P₀.qC P₀.τD P₀.qD
    P₀.physical P₀.sameZero P₀.ref₀ P₀.ref₁ P₀.wait
  obtain ⟨C₁,p₁,core₁⟩ := orig α h Z P₁.τ P₁.q x₁ P₁.τC P₁.qC P₁.τD P₁.qD
    P₁.physical P₁.sameZero P₁.ref₀ P₁.ref₁ P₁.wait
  let C := max C₀ C₁
  have C0 : 0≤C := p₀.trans (le_max_left _ _)
  have bound₀ := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book α h Z x₀
    ((fun q : H.outside=>P₀.q q.val) '' K) C₀ C (le_max_left _ _) P₀.wait core₀
  have bound₁ := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book α h Z x₁
    ((fun q : H.outside=>P₁.q q.val) '' K) C₁ C (le_max_right _ _) P₁.wait core₁
  obtain ⟨d,d0,book⟩ := c30rLead14_actual_finite_material_collar_cover_pays_the_whole_outer_path_book
    α h Z J Y bands attached cover
  obtain ⟨A0,H0,_⟩ := c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq (frames 0) (temporal 0) cross
  have HP (p : B) (v : SpaceModel) : 0≤h p v v := by
    by_cases V : v=0
    · rw [V,map_zero]
    · exact (H0 p v V).le
  obtain ⟨q,q0,shift⟩ :=
    c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
      A D he hq frames (temporal 0) cross
  have all := c30rLead14_same_closed_filling_core_join_and_real_radial_pieces_pay_height α h Z
    x₀ x₁ _ _ C k d q kp.le d0 q0 P₀.wait bound₀ bound₁ (.single enter) (.single leave) book A0 HP shift
  let T := C+k+d
  let b₀ := 8*(1+q)*T
  have T0 : 0≤T := by dsimp only [T]; positivity
  have bP : 0≤b₀ := by dsimp only [b₀]; positivity
  have size : 4*(1+q)*(|-T|+|T|)=b₀ := by rw [abs_neg,abs_of_nonneg T0]; unfold b₀; ring
  have solutions : ∀ t∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ t := by
    apply c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
      A D he hq frames (temporal 0) cross x₀ b₀ bP
    intro t U u uS u0 P _ x
    rw [←size]
    exact all t U u (uS.of_le (by simp)) u0
      (c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
        A D he hq frames temporal cross t u uS P) x
  obtain ⟨u,uS,u0,Pu,Zu⟩ := solutions 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨solutions,u,c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
    A D F x₀ u he uS u0 Pu Zu (fun p y _=>(same p y).symm)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RLead14FilledPhysicalBand.actual_unrotated_marked_line_produces_both_real_outer_crossings
#print axioms EMClassification.Tod4.c30rTod5_the_identical_original_outer_radial_band_pays_the_whole_filled_old_shift_and_the_same_maximal_seed
