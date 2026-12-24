import C30RSeatSpin.OriginalPhysicalTheSameMeasuredDiracEqualityAndOneOldClosedCoreGiveTheFullOriginalForwardClassification
import C30RSeatSpin.OriginalPhysicalTheSameCountedEndsAndIntrinsicCutoffsPayTheOldPhysicalObserverSignedChargesAndAllCofinalTailsR3
import C30RSeatSpin.OriginalPhysicalTheSameCountedStaticEndProductsAndKomarLawGiveAllOldOpticalLimitsWithoutAnOldEndAtlasR2
import C30RSeatSpin.OriginalPhysicalTheUniformFinalLapseOnTheSameMarkedChartPaysTheOriginalClosedCoreBranchInputR2

/-! Physical positive mass and the true old observer come from the one
old graph's intrinsic cutoff prices. The already verified KN recognition
and the same MP optical development consume them and the original
counted spherical end products. There is no need to align the old
graph's coordinates with unrelated inner charts or to select a new
Gauss book, electrovacuum field, or final maximal graph. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix MeasureTheory Tod4 RestHarmonic PairedGeometry SpinEnd SpinClifford
  ChartCovariance StationaryRicci StationaryRotation StationaryTransform SpatialChartCovariance KNConverse SwitchedFlux
open EMClassification.PairedFlux EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 14500000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_actual_intrinsic_old_cutoffs_and_counted_original_end_products_take_the_measured_Dirac_equality_to_both_original_physical_model_branches
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k₀ : ℕ} {u₀ : Q→ℝ} {eOld : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D u₀ eOld) (tag : Ka.hasNativeWindows)
    (cut : ∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends₀ : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs Ka (Fin k₀))
    (R : OriginalC30RSignedDegreeSection H)
    (pADM : NNReal) (pAD : pADM<1) (lip : LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
    (σ : Q→H.actualOutsideOpen) (hs : ∀q,H.actualOrbitProjection (σ q)=q)
    (ν : (q : Q)→TVec (σ q).val)
    (C : ActualSpatialMetricAtlas Q) (o : Q)
    (view : C.chart o=eOld ∨ C.chart o=knActualReflectedPhysicalOrbitChart eOld)
    (orient : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (rOld : ℝ) (oldTarget : eOld.target={x | rOld<‖x‖})
    (I : Fin k₀→OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (start lo : Fin k₀→ℝ) (st : ∀i,lo i<start i)
    (It : ∀i,(I i).target=Ioi (lo i) ×ˢ (univ : Set ActualEndUnitSphere))
    (sameLabel : ∀i,(I i).source⊆(ends₀.P i).U)
    (Iclosed : ∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel : ∀i,∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends₀.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1)
    (countMark : Fin k₀→edgeComponents R.sectionSet)
    (material : ∀i,PhysicalReferenceForOneOriginalMark R (countMark i))
    (angle : ∀i,ActualEndUnitSphere≃ₜ↥(countMark i).val)
    (eventRead : ∀i s,lo i<s→∀y : ActualEndUnitSphere,
      ∃r : ↥(Ioo (0:ℝ) (material i).a),r.val=Real.exp (-s) ∧
        (I i).symm (s,y)=(material i).b (r,angle i y))
    (θ : ℝ) {t Scal : Q→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t Scal E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (physical : ∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q
      (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (zero : ∀q,defectQuadratic (G.S q)=0) (bound : ∃B:ℝ,0≤B ∧ ∀q,|Scal q|≤B)
    (spin : ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q)) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p := knActualPhysicalOriginalRadialPotential H D
    let u := fun q=>Real.log (p q+N q)
    let s := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β := Real.sqrt (Complex.normSq charge)
    ContMDiff CutModel RModel ∞ u₀ →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀w:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q w)=0) →
    (∀q,0<N q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).n=N q) →
    (∀a b x,x∈(C.chart a).source∩(C.chart b).source→ContDiffAt ℝ ∞ (C.transition a b) (C.chart a x)) →
    (∀i (ε:ℝ),0<ε→∃n,∀x∈knActualTrueOpenPhysicalInnerTail (ends₀.P i) n,N x<ε) →
    ∃ d : ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:Fin k₀,True) ∧
        ∃k:KNParameters,k.mass=D.sameADMMass ∧ k.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
          (k.degenerate↔d=0) ∧ k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
          MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
      ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
        ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
          (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
      ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro κ met N p u s far Qe Qm charge β oldSmooth phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions low
  let σo:=fun q=>D.product (u₀ q,q)
  let Inn:=fun i=>knActualTrueOpenPhysicalInnerTail (ends₀.P i)
  let Out:=knActualTrueOpenOriginalOuterTail eOld (max Ka.late.R D.productRadius)
  obtain ⟨os,_so,⟨n,un,normal,_ortho⟩,inh,mass,td,od,opened,_openOut,lives,disj,core,high,_phaseGiven⟩:=
    kn_actual_the_same_old_maximal_graph_and_counted_physical_cutoff_prices_supply_its_real_observer_positive_adm_and_all_actual_cofinal_tails H D Ka tag cut ends₀ oldSmooth
  obtain ⟨i⟩:=inh
  choose qₙ qn using lives i
  let inner := qₙ
  have trace : Tendsto (N∘inner) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨j,small⟩ := low i ε ep
    filter_upwards [eventually_ge_atTop j] with m hm
    rw [Function.comp_apply,Real.dist_eq,sub_zero,abs_of_nonneg (np (inner m)).le]
    exact small _ (td i hm (qn m))
  have sc:D.cutRadius<s:=(le_max_left D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  obtain ⟨_,d,dn,rad,jets,kn⟩:=
    the_actual_measured_zero_Gauss_book_and_its_same_improved_spinors_supply_the_original_harmonic_log_and_recognize_the_non_MP_spacetime_without_reselecting_any_native_chart_or_physical_field
      H D mass s sc sp pADM pAD lip Inn Out td od opened lives disj core high σo σ os hs n un
      (fun q=>(normal q).2) ν C orient θ G G₁ physical zero bound spin
      phase unit orth np ss spacelike ce ci cm pr nr inner trace low
  have mpRead (no : ¬(1-β^2-d^2≠0 ∨ 0<d)) :
      ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
        (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H := by
    letI : Nonempty ActualEndUnitSphere := ⟨⟨endUnitAxis 0,by
      simpa only [Metric.mem_sphere,dist_zero_right] using actual_recovery_end_axis_norm 0⟩⟩
    letI : CompactSpace ActualEndUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
    have dz:d=0:=le_antisymm (le_of_not_gt fun h=>no (Or.inr h)) dn
    have dz₂:d^2=0:=by rw [dz]; norm_num
    have betaEq:β^2=Complex.normSq charge:=Real.sq_sqrt (Complex.normSq_nonneg charge)
    have eq₀:1-β^2-d^2=0:=by by_contra h; exact no (Or.inl h)
    have unCharge:Complex.normSq charge=1:=by
      rw [dz₂,sub_zero,betaEq] at eq₀
      exact (sub_eq_zero.mp eq₀).symm
    let po:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    let N₁:=fun q=>(G.S q).n
    let ht:=fun q=>Real.log (po q+N₁ q)
    have pe:po=p:=
      (kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ hs mass).1
    have ne:N₁=N:=funext nr
    have hte:ht=u:=by unfold ht u; rw [pe,ne]
    have rd(q:Q):po q^2-(N₁ q)^2=0 ∧ 0<po q ∧ 0<N₁ q:=by
      rw [pe,ne]
      exact ⟨(rad q).1.trans dz₂,(rad q).2,np q⟩
    have pressure(q:Q):(G.S q).p=po q:=(pr q).trans (congrFun pe q).symm
    have jets₁(q:Q)(y:SpaceModel)(hy:y∈(C.chart q).target):
        HasFDerivAt (ht∘(C.chart q).symm)
          ((N₁ ((C.chart q).symm y))⁻¹ • fderiv ℝ (po∘(C.chart q).symm) y) y ∧
        actualRecoveryDensityLaplace (C.metric q) (ht∘(C.chart q).symm) y=0:=by
      rw [hte,pe,ne]
      exact jets q y hy
    have spinEq:(fun q=>Real.log ((G.S q).p+(G.S q).n))=ht:=by
      funext q
      change Real.log ((G.S q).p+(G.S q).n)=Real.log (po q+(G.S q).n)
      rw [pressure q]
    have spin₁:∀q,Nonempty (ActualLocalImprovedLimitAtPoint C ht q):=spinEq ▸ spin
    have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
      H D σ C ss ce ci spacelike cm).2
    let R₀ := max (max Ka.late.R D.productRadius) 0+1
    have later:max Ka.late.R D.productRadius<R₀:=(le_max_left _ _).trans_lt (lt_add_one _)
    have Rpos:0≤R₀:=(le_max_right _ _).trans (lt_add_one _).le
    let out := C.chart o
    have ws : out.source=eOld.source := by
      change (C.chart o).source=eOld.source
      rcases view with s|s
      · rw [s]
      · rw [s]
        ext x
        change (x∈eOld.source ∧ eOld x∈(univ:Set SpaceModel)) ↔ x∈eOld.source
        simp only [mem_univ,and_true]
    have wn (q : Q) : ‖out q‖=‖eOld q‖ := by
      rcases view with s|s
      · exact congrArg (fun e : OpenPartialHomeomorph Q SpaceModel=>‖e q‖) s
      · change ‖C.chart o q‖=‖eOld q‖
        rw [s]
        exact knActualSpatialDomainHodgeSignIsometry.norm_map (eOld q)
    have rr : Ka.late.R<R₀ := (le_max_left _ _).trans_lt later
    have outTarget : {y:SpaceModel|R₀≤‖y‖}⊆out.target := by
      intro y hy
      have hy' : Ka.late.R<‖y‖:=rr.trans_le hy
      rcases view with s|s
      · change y∈(C.chart o).target
        rw [s,←Ka.chartEq]
        exact Ka.endChart hy'
      · change y∈(C.chart o).target
        rw [s]
        change y∈(univ:Set SpaceModel) ∧ knActualSpatialDomainSignFlip.symm y∈eOld.target
        refine ⟨mem_univ _,?_⟩
        rw [←Ka.chartEq]
        apply Ka.endChart
        change Ka.late.R < ‖knActualSpatialDomainHodgeSignIsometry y‖
        simpa only [LinearIsometryEquiv.norm_map] using hy'
    have sepI : Pairwise (fun i j=>Disjoint (I i).source (I j).source) :=
      fun i j ne=>(ends₀.separate ne).mono (sameLabel i) (sameLabel j)
    have markedLate (i : Fin k₀) : ∃ n : ℕ,∀x∈knActualTrueOpenPhysicalInnerTail (ends₀.P i) n,
        x∈(I i).source ∧ start i+1≤(I i x).1 :=
      the_same_old_physical_inner_label_has_all_late_points_above_every_cut_of_its_already_matched_final_log_chart
        (ends₀.P i) (I i) (lo i) (start i) (st i) (It i) (realLabel i) (start i+1)
        ((st i).trans (lt_add_one _))
    choose n₀ fit using markedLate
    let b₀ := fun i=>(ends₀.P i).base+(n₀ i:ℝ)
    have b₀p (i : Fin k₀) : (ends₀.P i).base≤b₀ i := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have compactOld := ends₀.compactCore R₀ rr b₀ b₀p
    rw [Ka.chartEq] at compactOld
    let StaticCore : Set Q := {q|¬(q∈out.source ∧ R₀<‖out q‖) ∧
      ∀i,¬(q∈(I i).source ∧ start i<(I i q).1)}
    have dcI (i : Fin k₀) : IsOpen {q:Q|q∈(I i).source ∧ start i<(I i q).1} :=
      (I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Ioi
    have dcO : IsOpen {q:Q|q∈out.source ∧ R₀<‖out q‖} :=
      out.continuousOn.norm.isOpen_inter_preimage out.open_source isOpen_Ioi
    have scClosed : IsClosed StaticCore := by
      rw [show StaticCore=({q:Q|q∈out.source ∧ R₀<‖out q‖}∪
        (⋃i,{q:Q|q∈(I i).source ∧ start i<(I i q).1}))ᶜ by
          ext q
          simp only [StaticCore,mem_setOf_eq,mem_compl_iff,mem_union,mem_iUnion,not_or,not_exists]]
      exact (dcO.union (isOpen_iUnion dcI)).isClosed_compl
    have scComp : IsCompact StaticCore := by
      apply compactOld.of_isClosed_subset scClosed
      intro q hq
      refine ⟨?_,?_⟩
      · rintro ⟨a,b⟩
        exact hq.1 ⟨ws.symm ▸ a,(wn q).symm ▸ b⟩
      · intro i h
        obtain ⟨isrc,iq⟩ := fit i q h
        exact hq.2 i ⟨isrc,(lt_add_one _).trans_le iq⟩
    have farRead : ∀L:ℝ,∃T:ℝ,∀y:SpaceModel,T≤‖y‖→L<knActualPhysicalOriginalRadialPotential H D (out.symm y) := by
      intro L
      obtain ⟨m,big⟩ := high L
      let T := R₀+(m:ℝ)+1
      have Tr : R₀≤T := by dsimp only [T];linarith only [Nat.cast_nonneg (α:=ℝ) m]
      refine ⟨T,fun y hy=>?_⟩
      let q := out.symm y
      have yt : y∈out.target := outTarget (Tr.trans hy)
      have qs : q∈eOld.source := ws ▸ out.map_target yt
      have normEq : ‖eOld q‖=‖y‖ := (wn q).symm.trans (congrArg norm (out.right_inv yt))
      apply big q
      refine ⟨qs,?_⟩
      change max Ka.late.R D.productRadius+(m:ℝ)<‖eOld q‖
      rw [normEq]
      exact (show max Ka.late.R D.productRadius+(m:ℝ)<T by dsimp only [T];linarith only [later]).trans_le hy
    have physicalZero (q : Q) : (G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0 := by
      obtain ⟨_,el,mg,_,se⟩ := actual_zero_defect_fields (G.S q) (zero q)
      exact ⟨el,mg,se⟩
    have staticKomar :=
      kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
        H D mass s sc sp σo σ os hs n un (fun q=>(normal q).2) C orient θ G G₁.K physical pressure physicalZero rd unCharge phase ss ce ci
    have ceAt (q : Q) : ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q :=
      (ce q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q))
    obtain ⟨_,_Y,_A,centers,J,φ,_e,sign,phys,_src,_tgt,_ev,_lap,_d,_clock,_flow,done⟩ :=
      kn_actual_the_true_static_Dirac_branch_builds_one_physical_optical_development_then_classifies_using_only_the_actual_limits_of_that_same_development_on_named_ends
        H D mass s sc sp σo σ os hs n un (fun q=>(normal q).2) C orient θ G G₁.K physical pressure zero
        (fun q=>⟨(rd q).1,(rd q).2.1⟩) unCharge phase ss ce ci cm G₁.nSmooth
        (fun q y hy=>(jets₁ q y hy).1) (fun q y hy=>(jets₁ q y hy).2) pADM pAD lip
        o R₀ transitions (fun q y hy=>(gram q y hy).1) (fun q y hy=>(gram q y hy).2) spin₁
        (k:=k₀) (Ω:=ActualEndUnitSphere) eOld rOld oldTarget view cut oldInv (by
          intro Y _ Yg fields
          exact C30RSeatSpin.kn_actual_the_same_counted_spherical_products_and_original_static_komar_law_pay_every_optical_end_limit_without_an_old_end_atlas
            H D mass k₀ σ hs C o R₀ outTarget I start lo st It Iclosed sepI scComp farRead
            R countMark material angle eventRead θ staticKomar N₁ (fun q=>(rd q).2.2)
            ss ceAt Y _ Yg fields)
    exact ⟨centers,J,φ,sign,phys,done⟩

  refine ⟨d,dn,rad,kn,mpRead,?_⟩
  by_cases h : 1-β^2-d^2≠0 ∨ 0<d
  · obtain ⟨_,_,_,_,_,_,_,_,done⟩:=kn h
    exact done
  · obtain ⟨_,_,_,_,_,done⟩:=mpRead h
    exact done

#print axioms the_same_actual_intrinsic_old_cutoffs_and_counted_original_end_products_take_the_measured_Dirac_equality_to_both_original_physical_model_branches
end
end EMClassification.Tod3.Recovery

