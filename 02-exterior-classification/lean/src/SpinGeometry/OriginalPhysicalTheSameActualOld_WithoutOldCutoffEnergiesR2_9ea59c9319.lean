import C30RSeatSpin.OriginalPhysicalTheSameIntrinsicOldCutoffsAndActualCountedEndsJoinTheMeasuredDiracEqualityToBothOriginalModelsR2
import C30RSeatSpin.OriginalPhysicalTheSameCountedLogEndProductsPayEveryRealTruncationAndAllTheirOwnForwardTailsWithoutAnOldCutoffBookR2

/-! The actual old observer and ADM mass have already been paid by the
solved graph and its lapse traces. Both recognition branches use only
the true marked raw products, their compact cores, and the one harmonic
Cartesian end, without assigning cutoff energies to the old graph. -/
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

theorem the_same_positive_ADM_mass_old_unit_observer_and_literal_raw_spherical_tails_pay_both_original_classification_branches_without_old_cutoff_energies
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k₀ : ℕ} {u₀ : Q→ℝ} {eOld : OpenPartialHomeomorph Q SpaceModel}
    (mass : 0<D.sameADMMass) (inh : Nonempty (Fin k₀))
    (cut : ∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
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
    (sepI : Pairwise (fun i j=>Disjoint (I i).source (I j).source))
    (Iclosed : ∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (common : let T : Option (Fin k₀)→ℕ→Set Q := fun
      | none,j=>{q|q∈eOld.source ∧ Real.exp (j:ℝ)<‖eOld q‖}
      | some i,j=>{q|q∈(I i).source ∧ (j:ℝ)<(I i q).1}
      ∀ᶠ j in atTop, IsCompact (⋃ i,T i j)ᶜ)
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
    (∃ n:(q:Q)→TVec (D.product (u₀ q,q)).val,
      (∀q,H.g (D.product (u₀ q,q)).val (n q) (n q)= -1) ∧
      (∀q,-H.g (D.product (u₀ q,q)).val (D.a⁻¹ • H.T (D.product (u₀ q,q)).val) (n q)∈Ioo (0:ℝ) 1)) →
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
    (∀i (ε:ℝ),0<ε→∃d:ℝ,∀x∈(I i).source,d<(I i x).1→N x<ε) →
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
  classical
  intro κ met N p u s far Qe Qm charge β oldNormal phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions lowRaw
  let σo:=fun q=>D.product (u₀ q,q)
  have os (q:Q) : H.actualOrbitProjection (σo q)=q := D.orbit _ _
  obtain ⟨n,un,normal⟩ := oldNormal
  let base := max D.productRadius rOld
  let Inn (i:Fin k₀) (n:ℕ) : Set Q := {q|q∈(I i).source ∧ start i+(n:ℝ)<(I i q).1}
  let Out := knActualTrueOpenOriginalOuterTail eOld base
  let T : Option (Fin k₀)→ℕ→Set Q := fun
    | none,j=>{q|q∈eOld.source ∧ Real.exp (j:ℝ)<‖eOld q‖}
    | some i,j=>{q|q∈(I i).source ∧ (j:ℝ)<(I i q).1}
  have compT : ∀ᶠ j in atTop,IsCompact (⋃i,T i j)ᶜ := common
  have align (T₁ : Option (Fin k₀)→ℕ→Set Q) (eq : ∀i j,T₁ i j=T i j) :
      ∀ᶠ j in atTop,IsCompact (⋃i,T₁ i j)ᶜ := by
    rw [show T₁=T from funext fun i=>funext (eq i)]
    exact compT
  letI : Nonempty ActualEndUnitSphere := ⟨⟨endUnitAxis 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using actual_recovery_end_axis_norm 0⟩⟩
  obtain ⟨td,od,opened,_openOut,lives,disj,core⟩ :=
    rest_mass_the_exact_same_physical_inner_products_provide_their_nonempty_nested_open_tails_and_the_actual_cofinal_compact_cores
      eOld I lo start base (fun _ => inferInstance) It sepI (by apply align; intro i j; cases i <;> rfl)
  have small (i:Fin k₀) (ε:ℝ) (he:0<ε) : ∃m,∀x∈Inn i m,N x<ε := by
    obtain ⟨d,h⟩ := lowRaw i ε he
    obtain ⟨m,hm⟩ := exists_nat_gt (d-start i)
    have dm : d<start i+(m:ℝ) := by linarith only [hm]
    exact ⟨m,fun x hx=>h x hx.1 (dm.trans hx.2)⟩
  obtain ⟨i⟩:=inh
  choose qₙ qn using lives i
  let inner := qₙ
  have trace : Tendsto (N∘inner) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨j,low⟩ := small i ε ep
    filter_upwards [eventually_ge_atTop j] with m hm
    rw [Function.comp_apply,Real.dist_eq,sub_zero,abs_of_nonneg (np (inner m)).le]
    exact low _ (td i hm (qn m))
  have sc:D.cutRadius<s:=(le_max_left D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  have high : ∀z:ℝ,∃m,∀q∈Out m,z<knActualPhysicalOriginalRadialPotential H D q := by
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let raw:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential (far.ernst ψ) (restTimeWrittenSlice τ y)).re
    have estimate:=kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds H τ D mass s sc sp
    have asympt:=kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail raw D.sameADMMass⁻¹ base (inv_pos.mpr mass) estimate
    intro z
    obtain ⟨m,hm⟩:=asympt z
    refine ⟨m,fun q hq=>?_⟩
    have qs:q∈eOld.source:=hq.1
    have qr:base+(m:ℝ)<‖eOld q‖:=hq.2
    have dp:D.productRadius<‖eOld q‖:=(le_max_left _ _).trans_lt ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans_lt qr)
    have measured:=kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D (eOld q) dp
    have exactPoint:=cut (eOld q) (eOld.map_source qs)
    rw [eOld.left_inv qs] at exactPoint
    change z < -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (D.product (0,q)).val)).re
    rw [exactPoint,←measured]
    exact hm (eOld q) qr
  obtain ⟨_,d,dn,rad,jets,kn⟩:=
    the_actual_measured_zero_Gauss_book_and_its_same_improved_spinors_supply_the_original_harmonic_log_and_recognize_the_non_MP_spacetime_without_reselecting_any_native_chart_or_physical_field
      H D mass s sc sp pADM pAD lip Inn Out td od opened lives disj core high σo σ os hs n un
      normal ν C orient θ G G₁ physical zero bound spin
      phase unit orth np ss spacelike ce ci cm pr nr inner trace small
  have mpRead (no : ¬(1-β^2-d^2≠0 ∨ 0<d)) :
      ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
        (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H := by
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
    let R₀ := max base 0+1
    have later:base<R₀:=(le_max_left _ _).trans_lt (lt_add_one _)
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
    have rr : rOld<R₀ := (le_max_right _ _).trans_lt later
    have outTarget : {y:SpaceModel|R₀≤‖y‖}⊆out.target := by
      intro y hy
      have hy' : rOld<‖y‖:=rr.trans_le hy
      rcases view with s|s
      · change y∈(C.chart o).target
        rw [s,oldTarget]
        exact hy'
      · change y∈(C.chart o).target
        rw [s]
        change y∈(univ:Set SpaceModel) ∧ knActualSpatialDomainSignFlip.symm y∈eOld.target
        refine ⟨mem_univ _,?_⟩
        rw [oldTarget]
        change rOld < ‖knActualSpatialDomainHodgeSignIsometry y‖
        simpa only [LinearIsometryEquiv.norm_map] using hy'
    let StaticCore : Set Q := {q|¬(q∈out.source ∧ R₀<‖out q‖) ∧
      ∀i,¬(q∈(I i).source ∧ start i<(I i q).1)}
    have cmp := rest_mass_the_actual_common_cofinal_cuts_of_one_marked_harmonic_and_log_roster_pay_all_separately_truncated_compact_cores
      eOld I (by apply align; intro i j; cases i <;> rfl) R₀ start
    have eqCore : StaticCore={q:Q|¬(q∈eOld.source ∧ R₀<‖eOld q‖) ∧
        ∀i,¬(q∈(I i).source ∧ start i<(I i q).1)} := by
      ext q
      simp only [StaticCore,mem_setOf_eq,ws,wn q]
    have scComp : IsCompact StaticCore := eqCore.symm ▸ cmp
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
      change base+(m:ℝ)<‖eOld q‖
      rw [normEq]
      exact (show base+(m:ℝ)<T by dsimp only [T];linarith only [later]).trans_le hy
    have physicalZero (q : Q) : (G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0 := by
      obtain ⟨_,el,mg,_,se⟩ := actual_zero_defect_fields (G.S q) (zero q)
      exact ⟨el,mg,se⟩
    have staticKomar :=
      kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
        H D mass s sc sp σo σ os hs n un normal C orient θ G G₁.K physical pressure physicalZero rd unCharge phase ss ce ci
    have ceAt (q : Q) : ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q :=
      (ce q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q))
    obtain ⟨_,_Y,_A,centers,J,φ,_e,sign,phys,_src,_tgt,_ev,_lap,_d,_clock,_flow,done⟩ :=
      kn_actual_the_true_static_Dirac_branch_builds_one_physical_optical_development_then_classifies_using_only_the_actual_limits_of_that_same_development_on_named_ends
        H D mass s sc sp σo σ os hs n un normal C orient θ G G₁.K physical pressure zero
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

#print axioms the_same_positive_ADM_mass_old_unit_observer_and_literal_raw_spherical_tails_pay_both_original_classification_branches_without_old_cutoff_energies
end
end EMClassification.Tod3.Recovery


