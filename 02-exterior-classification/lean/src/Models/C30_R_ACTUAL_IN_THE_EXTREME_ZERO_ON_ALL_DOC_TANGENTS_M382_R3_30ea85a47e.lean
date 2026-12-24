import TOD2_C30R_ACTUAL_THE_ZERO_SHIFT_BRANCH_OF_THE_SAME_REGISTERED_ORIGINAL_DIRAC_SECTION_IS_STRICTLY_STATIC_FOR_BOTH_PHYSICAL_METRICS_ON_THE_ENTIRE_TRUE_DOC_WITH_THE_SAME_ORTHOGONAL_CLOCK_M133
import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import integration_tod3.RecoveryActualMPInverseFullJets
import integration_tod3.SpinActualOneSidedTrueCompactSequence

/-! The complementary, extreme static branch of the same original Dirac book. Separate the two original physical charges, recover the literal conformastatic metric, and recover both original Maxwell parts before any model centers or developed frame are supplied. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- C30R 5162--5199. The slot does not register the two charge coefficients themselves.
Their *norm* is rederived from the actual same-room mass, its Gauss identity and
the unscaled, signed ADM charges. The result is invariant under the original EM phase. -/
theorem kn_actual_the_one_real_Dirac_slot_per_original_orbit_and_its_same_signed_ADM_charge_ratio_fix_the_exact_constant_norm_of_the_original_Killing_shift_and_axial_potential_and_both_branches
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ d:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq Q)
    let c₀:=1-β^2-d^2
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-((G.S q).n)^2=d^2) →
      0≤c₀ ∧ β^2+d^2≤1 ∧
      (∀q,(G.S q).a^2+(G.S q).j^2=β^2 ∧ (G.S q).m=p q+1-β^2/2 ∧
        G.b q=(V q).im ∧ G.db q= -cross3 (G.X q) (G.fE q) ∧
        sq3 (G.X q)+(V q).im^2=c₀ ∧
        (G.S q).n^2-sq3 (G.X q)=(p q)^2+(V q).im^2+β^2-1) ∧
      (c₀=0 ↔ ∀q,G.X q=0 ∧ (V q).im=0) ∧
      (0<c₀ ↔ ∀q,G.X q≠0 ∨ (V q).im≠0):=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p c far Qe Qm Q β c₀ t R E₀ Z G K marked preg zero gap
  have ratio:= (kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event H τ D mp s sc sp θ σ sec C G.S K G.fE G.X G.db G.b marked
    (fun q=>⟨(zero q).1,(zero q).2.1⟩)).1
  have cs:Complex.normSq c=1:=by
    change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have bs:β^2=Complex.normSq Q:=Real.sq_sqrt (Complex.normSq_nonneg Q)
  have actual(q:OrbitSpace H.flow H.outside):(G.S q).m=p q+1-β^2/2 ∧ G.b q=(V q).im:=by
    let e:=C.chart q
    let α:=D.a⁻¹
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let j:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let y:=restTimeWrittenSlice 0 (e q)
    have loc:=kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ H D σ sec e
    have point:j y=(σ q).val:=by
      have v:=loc.1 (e q)
      rw [e.left_inv (C.memSource q)] at v
      exact v
    obtain ⟨P,_,read,cen,rot,safe,_,marks⟩:=marked q
    let Er:=knActualRawPhysicalMarkedErnst H D∘j
    let U:=originalU Er
    let δ:=registeredAngleD U (Real.pi/2)
    let Φ:=fun z:E=>c*P.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
    let Φ₂:=knActualOriginalReducedSecondPotential Er
    have atV:V q=Φ₂ y:=by
      have v:=congrFun loc.2.1 (e q)
      change V (e.symm (e q))=Φ₂ y at v
      rwa [e.left_inv (C.memSource q)] at v
    obtain ⟨_,_,_,_,_,_,_,_,brow,_,_,_,_,mass,_⟩:=marks
    have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator _ _ _ _ _ _ rot y cen (safe y cen)
    have den:δ y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) (Real.pi/2))=_;rw [kn_sZero_actual_angle_uses_U]
    have pot:Φ₂ y= -(1-U y)/U y:=by
      change -(sinAngle (Real.pi/2))*(1-U y)/chiAngle (U y) (Real.pi/2)=_
      rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    have proj:Φ y/U y=c*Q:=by
      have h:=ratio (σ q).val (σ q).property
      change c*Complex.mk (α*D.electric (P.read y).val) (α*D.magnetic (P.read y).val)/U y=_
      rw [read]
      change knActualOriginalChargeRatioAt H D c (j y)=c*Q
      rw [point];exact h
    have nr:Complex.normSq (Φ y/U y)=β^2:=by rw [proj,Complex.normSq_mul,cs,one_mul,bs]
    have algebra:=kn_actual_the_same_complex_reciprocal_ernst_and_the_two_rotated_potential_rows_pay_the_full_Bochner_mass_identity (U y) (Φ y) 1 un (by simp)
    rw [one_mul] at algebra
    have fr:=rot.fErnst y cen
    rw [actual_norm_stationTime_is_coordinate] at fr
    have math:(1+P.metric y 0 0)/(2*δ y)= -(Φ₂ y).re+1-Complex.normSq (Φ y/U y)/2:=by
      apply (div_eq_iff (mul_ne_zero (by norm_num) (den.symm ▸ (Complex.normSq_pos.mpr un).ne'))).mpr
      rw [pot,den]
      linarith only [algebra,fr]
    constructor
    · change (G.S q).m= -(V q).re+1-β^2/2
      rw [atV,←nr]
      exact mass.trans math
    · change G.b q=(V q).im
      rw [atV];exact brow
  have one(q:OrbitSpace H.flow H.outside):
      (G.S q).a^2+(G.S q).j^2=β^2 ∧ (G.S q).m=p q+1-β^2/2 ∧
        G.b q=(V q).im ∧ G.db q= -cross3 (G.X q) (G.fE q) ∧
        sq3 (G.X q)+(V q).im^2=c₀ ∧
        (G.S q).n^2-sq3 (G.X q)=(p q)^2+(V q).im^2+β^2-1:=by
    obtain ⟨m,b⟩:=actual q
    have mr:=(G.S q).m_exact
    rw [preg q,m] at mr
    have ch:(G.S q).a^2+(G.S q).j^2=β^2:=by linarith only [mr]
    have rot:=G.mix q
    rw [(G.S q).W_exact,preg q,ch,b] at rot
    have k:=gap q
    have db:=G.dbExact q
    rw [(zero q).2.2,smul_zero,zero_sub] at db
    exact ⟨ch,m,b,db,by dsimp only [c₀];linarith only [rot,k],by linarith only [rot]⟩
  let r:=max H.R 0+1
  have rp:0<r:=(le_max_right H.R 0).trans_lt (lt_add_one _)
  let v:=r • endUnitAxis 0
  have rv:‖v‖=r:=by simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos rp,actual_recovery_end_axis_norm,mul_one]
  let q₀:=H.actualTailQuotient (⟨v,rv.symm ▸ ((le_max_left H.R 0).trans_lt (lt_add_one _))⟩:H.FarLabel)
  have norm(q:OrbitSpace H.flow H.outside):sq3 (G.X q)+(V q).im^2=c₀:=(one q).2.2.2.2.1
  have cpos:0≤c₀:=by linarith only [norm q₀,norm_sq3_nonneg (G.X q₀),sq_nonneg (V q₀).im]
  have atzero(q:OrbitSpace H.flow H.outside):c₀=0 ↔ G.X q=0 ∧ (V q).im=0:=by
    constructor
    · intro h
      have n:=norm q
      rw [h] at n
      exact ⟨(norm_sq3_zero _).mp (by linarith only [n,norm_sq3_nonneg (G.X q),sq_nonneg (V q).im]),
        by nlinarith only [n,norm_sq3_nonneg (G.X q),sq_nonneg (V q).im]⟩
    · rintro ⟨x,b⟩
      have h:=norm q
      rw [x,b,(norm_sq3_zero _).mpr rfl] at h
      linarith only [h]
  refine ⟨cpos,by dsimp only [c₀] at cpos;linarith only [cpos],one,⟨fun h q=>(atzero q).mp h,fun h=>(atzero q₀).mpr (h q₀)⟩,?_⟩
  constructor
  · intro h q
    by_contra! bad
    exact (ne_of_gt h) ((atzero q).mpr bad)
  · intro h
    apply lt_of_le_of_ne cpos
    intro bad
    exact (h q₀).elim (fun z=>z ((atzero q₀).mp bad.symm).1) (fun z=>z ((atzero q₀).mp bad.symm).2)



/-- In the d₀=C₀=0 branch the distinguished potential, time coefficient and
entire original metric have the conformastatic MP normalization *before choosing
a development or any centers*: H_MP=1+1/N, spatial base metric N²h. This is
an original all-DOC identity, with both measured ADM charges and the actual
projected four-tangents, including time-dependent observations. -/
theorem kn_actual_the_double_zero_branch_of_one_genuine_original_Dirac_Gauss_equality_has_the_full_conformastatic_original_metric_with_the_literal_Majumdar_Papapetrou_harmonic_scale_on_all_DOC_tangents
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let U:=fun z:M=>(1-knActualRawPhysicalMarkedErnst H D z)/2
    let Φ:=knActualOriginalCoulombPotentialAt H D
    let hor:=fun (z:M)(v:TVec z)=>v-dt z v • T z
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq Q=1 →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀z:H.actualOutsideOpen,let q:=H.actualOrbitProjection z
      let L:=1+(N q)⁻¹
      1<L ∧ p q=N q ∧ U z.val=(((1+N q)⁻¹:ℝ):ℂ) ∧ Φ z.val=Q*U z.val ∧
      H.g z.val (T z.val) (T z.val)= -(L⁻¹)^2 ∧
      ∀u v:TVec z.val,H.g z.val u v= -(L⁻¹)^2*dt z.val u*dt z.val v+
        L^2*((N q)^2*g₀ z.val (hor z.val u) (hor z.val v)):=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt T g₀ U Φ hor t R E₀ Z G K N src preg zero rad extremal ss ce ci
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  have cn:c≠0:=by
    have norm:Complex.normSq c=1:=by
      change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    intro bad
    rw [bad,Complex.normSq_zero] at norm
    exact zero_ne_one norm
  have both:=kn_actual_the_one_real_Dirac_slot_per_original_orbit_and_its_same_signed_ADM_charge_ratio_fix_the_exact_constant_norm_of_the_original_Killing_shift_and_axial_potential_and_both_branches H D mass r rc rp σ sec C θ 0 G K src preg zero
    (fun q=>by simpa only [zero_pow (by decide:2≠0)] using (rad q).1)
  have c₀:1-(Real.sqrt (Complex.normSq Q))^2-(0:ℝ)^2=0:=by rw [Real.sq_sqrt (Complex.normSq_nonneg Q),extremal];norm_num
  have ident:=both.2.2.2.1.mp c₀
  have ratio:= (kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event H τ D mass r rc rp θ σ sec C G.S K G.fE G.X G.db G.b src
    (fun q=>⟨(zero q).1,(zero q).2.1⟩)).1
  have stat:=kn_actual_the_zero_shift_read_in_one_genuine_physical_Dirac_frame_per_orbit_makes_the_original_and_transformed_Killing_fields_strictly_timelike_on_the_whole_true_DOC_with_identical_orthogonal_clock_hyperplanes H D σo σ os sec n un la C θ G.S K G.fE G.X G.db G.b src (fun q=>(ident q).1) ss ce ci
  intro z q L
  let x:=z.val
  let N₀:=N q
  have np:0<N₀:=(rad q).2.2
  have h1:0<1+N₀:=by linarith only [np]
  have plus:0<p q+N₀:=add_pos (rad q).2.1 np
  have pn:p q=N q:=by
    have prod:(p q-N₀)*(p q+N₀)=0:=by nlinarith only [(rad q).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right plus.ne')
  have us:U x=U (σ q).val:=by
    let t₀:=(D.product.symm z).1-(D.product.symm (σ q)).1
    have arrive:H.flow.eval t₀ (σ q).val=x:=actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time H D σ sec z
    exact (congrArg U arrive).symm.trans (congrArg (fun y:ℂ=>(1-y)/2) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D (σ q).val (σ q).property t₀))
  have up:0<(U x).re:=(kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x z.property).2.1
  have u0:U x≠0:=fun h=>by rw [h] at up;exact (lt_irrefl 0) up
  have form:V q= -(1-U x)/U x:=by
    rw [us]
    change -(sinAngle (Real.pi/2))*(1-U (σ q).val)/chiAngle (U (σ q).val) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have vre:(V q).re= -N₀:=by change -(V q).re=N₀ at pn;linarith only [pn]
  have vv:V q= -(N₀:ℂ):=Complex.ext (by simpa only [Complex.neg_re,Complex.ofReal_re] using vre)
      (by simpa only [Complex.neg_im,Complex.ofReal_im,neg_zero] using (ident q).2)
  have inv:1-V q=(U x)⁻¹:=by rw [form];field_simp [u0];ring
  have ureal:U x=((1+N₀)⁻¹:ℝ):=by
    rw [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
    have b:1-V q=1+(N₀:ℂ):=by rw [vv,sub_neg_eq_add]
    rw [←b,inv,inv_inv]
  have cΦ:Φ x=Q*U x:=by
    have hr:c*Φ x/U x=c*Q:=ratio x z.property
    apply mul_left_cancel₀ cn
    exact ((div_eq_iff u0).mp hr).trans (mul_assoc c Q (U x))
  have nm:Complex.normSq (U x)=((1+N₀)⁻¹)^2:=by
    rw [ureal]
    change (1+N₀)⁻¹*(1+N₀)⁻¹+0*0=((1+N₀)⁻¹)^2
    ring
  have sq:Complex.normSq (Φ x)=((1+N₀)⁻¹)^2:=by rw [cΦ,Complex.normSq_mul,extremal,one_mul,nm]
  have f:(knActualRawPhysicalMarkedErnst H D x).re= -H.g x (T x) (T x)-Complex.normSq (Φ x):=by
    let α:=D.a⁻¹
    have old:H.g x (T x) (T x)=α^2*H.g x (H.T x) (H.T x):=by
      change H.g x (α • H.T x) (α • H.T x)=_
      rw [(H.g x (α • H.T x)).map_smul,(H.g x).map_smul]
      change α*(α*H.g x (H.T x) (H.T x))=_
      ring
    rw [old]
    have er:(knActualRawPhysicalMarkedErnst H D x).re= -(α^2*H.g x (H.T x) (H.T x))-(α*D.electric x)^2-(α*D.magnetic x)^2:=by
      simp only [knActualRawPhysicalMarkedErnst, α, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
        sub_self, add_zero]
    rw [er]
    change _= -(α^2*H.g x (H.T x) (H.T x))-((α*D.electric x)*(α*D.electric x)+(α*D.magnetic x)*(α*D.magnetic x))
    ring
  have two:(2:ℂ)*U x=1-knActualRawPhysicalMarkedErnst H D x:=by change 2*((1-_)/2)=_;ring
  have tRe : (2:ℂ).re = 2 := by norm_num
  have tIm : (2:ℂ).im = 0 := by norm_num
  have rr:=congrArg Complex.re two
  simp only [Complex.mul_re,tRe,tIm,zero_mul,sub_zero,Complex.sub_re,Complex.one_re,ureal,Complex.ofReal_re,f,sq] at rr
  have key: ((1+N₀)⁻¹)^2-2*(1+N₀)⁻¹+1=(L⁻¹)^2:=by
    change _=((1+N₀⁻¹)⁻¹)^2
    field_simp [np.ne',h1.ne',show 1+N₀⁻¹≠0 by positivity] <;> ring
  have tt:H.g x (T x) (T x)= -(L⁻¹)^2:=by linarith only [rr,key]
  have scale:L^2*N₀^2*((1+N₀)⁻¹)^2=1:=by
    change (1+N₀⁻¹)^2*N₀^2*((1+N₀)⁻¹)^2=1
    field_simp [np.ne',h1.ne'] <;> ring
  have ct:dt x (T x)=(1:ℝ):=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss z
  have splits(v:TVec x):dt x (hor x v)=0:=by
    change dt x (v-dt x v • T x)=0
    rw [map_sub,map_smul,ct,smul_eq_mul,mul_one,sub_self]
  have left(v:TVec x):H.g x (T x) (hor x v)=0:=by rw [((stat x z.property).2.2.2 (hor x v)).1,splits,mul_zero]
  have right(v:TVec x):H.g x (hor x v) (T x)=0:=
    (actualMetric_symmetry H.g H.lorentz x (hor x v) (T x)).trans (left v)
  let δ:=Complex.normSq (chiAngle (U x) (Real.pi/2))
  have dn:δ=((1+N₀)⁻¹)^2:=by change Complex.normSq (chiAngle (U x) (Real.pi/2))=_;rw [kn_sZero_actual_angle_uses_U,nm]
  let w:=knActualOriginalSectionPrimitiveCLM (H.g x) (T x) (dt x) δ
  let J:=knActualOriginalSectionRankCLM (T x) w δ
  have kept(v:TVec x):J (hor x v)=hor x v:=by
    have flat:w (hor x v)=0:=by
      change -(δ/(1+H.g x (T x) (T x)))*H.g x (T x) (hor x v)+(1-δ/(1+H.g x (T x) (T x)))*dt x (hor x v)=0
      rw [left,splits,mul_zero,mul_zero,add_zero]
    change hor x v+(δ⁻¹*w (hor x v)) • T x=hor x v
    rw [flat,mul_zero,zero_smul,add_zero]
  have base(u v:TVec x):g₀ x (hor x u) (hor x v)=δ*H.g x (hor x u) (hor x v):=by
    change δ*H.g x (J (hor x u)) (J (hor x v))=_
    rw [kept,kept]
  refine ⟨by change 1<1+N₀⁻¹;linarith only [inv_pos.mpr np],pn,ureal,cΦ,tt,?_⟩
  intro u v
  have eu:hor x u+dt x u • T x=u:=sub_add_cancel _ _
  have ev:hor x v+dt x v • T x=v:=sub_add_cancel _ _
  have decomp:H.g x u v=H.g x (hor x u) (hor x v)+H.g x (T x) (T x)*dt x u*dt x v:=by
    calc
      H.g x u v=H.g x (hor x u+dt x u • T x) (hor x v+dt x v • T x):=by rw [eu,ev]
      _=_:=by
        simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,left,right,mul_zero,add_zero,zero_add]
        ring
  rw [decomp,tt,base,dn]
  calc
    _= -(L⁻¹)^2*dt x u*dt x v+1*H.g x (hor x u) (hor x v):=by ring
    _= -(L⁻¹)^2*dt x u*dt x v+(L^2*N₀^2*((1+N₀)⁻¹)^2)*H.g x (hor x u) (hor x v):=by rw [scale]
    _=_:=by
      change _= -(L⁻¹)^2*dt x u*dt x v+L^2*(N₀^2*(((1+N₀)⁻¹)^2*H.g x (hor x u) (hor x v)))
      ring

/- The electric seed in the double-zero branch is the literal d(1/H_MP)∧dτ.
Both parts of the original, unrotated Maxwell tensor, with its own old Hodge,
are read from this single seed by the measured complex charge. This is a
pointwise identity of actual 4-tensors on the entire DOC, not an assumption
about a polar chart or an integral at infinity. -/
set_option maxHeartbeats 12000000 in
theorem kn_actual_the_double_zero_original_Dirac_branch_gives_the_full_original_Faraday_and_its_marked_Hodge_as_one_dyonic_rotation_of_the_actual_differential_of_the_inverse_MP_scale_wedged_with_the_same_DOC_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let U:=fun z:M=>(1-knActualRawPhysicalMarkedErnst H D z)/2
    let p₄:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let f:=fun z:M=>(1+(p₄ z)⁻¹)⁻¹
    let seed:MetricField M:=fun x=>
      let df:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel f x
      df.smulRight (dt x)-(dt x).smulRight df
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq Q=1 →
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀z:H.actualOutsideOpen,let q:=H.actualOrbitProjection z
      p₄ z.val=N q ∧ f z.val=(1+(N q)⁻¹)⁻¹ ∧ MDifferentiableAt STModel RModel f z.val ∧
      ∀u v:TVec z.val,
        knActualIntrinsicComplexPairRead (H.F z.val,actualOrientedDual D.orientation H.g H.F z.val) u v=
          Q*knActualIntrinsicComplexPairRead (seed z.val,actualOrientedDual D.orientation H.g seed z.val) u v:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt T U p₄ f seed c t R E₀ Z G K N src preg zero rad extremal phase ss ce ci
  let B:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
  let β:=Real.sqrt (Complex.normSq Q)
  let W:=actualOrientedDual D.orientation H.g H.F
  let rot:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
  let dualrot:=actualOrientedDual D.orientation H.g rot
  have beta:β=1:=by change Real.sqrt (Complex.normSq Q)=1;rw [extremal,Real.sqrt_one]
  have invphase:Complex.mk (Real.cos θ) (-Real.sin θ)=Q:=by
    have cq:c*Q=1:=by
      have h:=(rest_mass_actual_single_phase_normalizes_signed_charge Q).2
      rw [←phase] at h
      change c*Q=(β:ℂ) at h
      simpa only [beta,Complex.ofReal_one] using h
    have nc:(Complex.mk (Real.cos θ) (-Real.sin θ))*c=1:=by
      apply Complex.ext
      · change Real.cos θ*Real.cos θ-(-Real.sin θ)*Real.sin θ=1
        nlinarith only [Real.sin_sq_add_cos_sq θ]
      · change Real.cos θ*Real.sin θ+(-Real.sin θ)*Real.cos θ=0
        ring
    calc
      _=(Complex.mk (Real.cos θ) (-Real.sin θ))*(c*Q):=by rw [cq,mul_one]
      _=Q:=by rw [←mul_assoc,nc,one_mul]
  have model:=kn_actual_the_double_zero_branch_of_one_genuine_original_Dirac_Gauss_equality_has_the_full_conformastatic_original_metric_with_the_literal_Majumdar_Papapetrou_harmonic_scale_on_all_DOC_tangents H D mass r rc rp σo σ os sec n un la C θ G K src preg zero rad extremal ss ce ci
  have cls:=kn_actual_the_one_real_Dirac_slot_per_original_orbit_and_its_same_signed_ADM_charge_ratio_fix_the_exact_constant_norm_of_the_original_Killing_shift_and_axial_potential_and_both_branches H D mass r rc rp σ sec C θ 0 G K src preg zero
    (fun q=>by simpa only [zero_pow (by decide:2≠0)] using (rad q).1)
  have c₀:1-(Real.sqrt (Complex.normSq Q))^2-(0:ℝ)^2=0:=by rw [Real.sq_sqrt (Complex.normSq_nonneg Q),extremal];norm_num
  have both:=cls.2.2.2.1.mp c₀
  have stat:=kn_actual_the_zero_shift_read_in_one_genuine_physical_Dirac_frame_per_orbit_makes_the_original_and_transformed_Killing_fields_strictly_timelike_on_the_whole_true_DOC_with_identical_orthogonal_clock_hyperplanes H D σo σ os sec n un la C θ G.S K G.fE G.X G.db G.b src (fun q=>(both q).1) ss ce ci
  have inv:=kn_actual_the_original_global_Einstein_Maxwell_metric_and_dyonic_Faraday_are_the_genuine_intrinsic_inverse_of_the_same_transformed_metric_and_second_field_on_every_physical_tangent_including_at_null_Killing_events_and_zero_charge H τ D mass r rc rp σo σ os sec n un la C orient θ G.S K G.fE G.X G.db G.b src (fun q=>⟨(zero q).1,(zero q).2.1⟩) phase ss ce ci
  have rows:=kn_actual_the_one_chosen_zero_Dirac_electric_magnetic_and_second_magnetic_readings_on_each_original_orbit_give_the_two_true_electromagnetic_fields_F1_zero_and_F2_the_negative_clock_wedge_the_radial_potential_throughout_the_entire_DOC_without_a_zero_shift_or_any_independent_tetrad H D σo σ os sec n un la C orient θ G.S K G.fE G.X G.db G.b src zero ss ce ci
  have pure(x:M)(hx:x∈H.outside):
      let z:H.actualOutsideOpen:=⟨x,hx⟩
      let q:=H.actualOrbitProjection z
      p₄ x=N q ∧ f x=(1+(N q)⁻¹)⁻¹ ∧ MDifferentiableAt STModel RModel f x ∧ rot x=seed x:=by
    intro z q
    have pq:p₄ x=p q:=by
      let s:=(D.product.symm z).1-(D.product.symm (σ q)).1
      have arrive:H.flow.eval s (σ q).val=x:=actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time H D σ sec z
      have er:=kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D (σ q).val (σ q).property s
      exact (congrArg p₄ arrive).symm.trans (congrArg (fun b:ℂ=> -(knActualReducedErnstValueAt b).re) er)
    have pn:p₄ x=N q:=pq.trans (model z).2.1
    have pos:0<p₄ x:=pn.symm ▸ (rad q).2.2
    have ur:U x=(((1+p₄ x)⁻¹:ℝ):ℂ):=by rw [pn];exact (model z).2.2.1
    have nz:U x≠0:=by rw [ur];exact_mod_cast inv_ne_zero (show (1+p₄ x)≠0 by positivity)
    have uRat:U x/star (U x)=1:=by
      have sc:star (U x)=U x:=by rw [ur];exact Complex.conj_ofReal _
      rw [sc,div_self nz]
    let δ:=Complex.normSq (chiAngle (U x) (Real.pi/2))
    have dm:δ=mpScale (p₄ x):=by
      change Complex.normSq (chiAngle (U x) (Real.pi/2))=((1+p₄ x)^2)⁻¹
      rw [kn_sZero_actual_angle_uses_U,ur,←inv_pow]
      change (1+p₄ x)⁻¹*(1+p₄ x)⁻¹+0*0=((1+p₄ x)⁻¹)^2
      ring
    have pd:=kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator H D x hx nz
    let dp:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel p₄ x
    let df:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel f x
    have sc:=actual_MP_Maxwell_potential_full_fderiv id (p₄ x) (ContinuousLinearMap.id ℝ ℝ) pos (hasFDerivAt_id _)
    have diff:=sc.hasMFDerivAt.comp x pd.hasMFDerivAt
    have deriv(v:TVec x):df v=δ*dp v:=by
      rw [dm]
      change mfderiv STModel RModel ((fun h:ℝ=>(1+(id h)⁻¹)⁻¹)∘p₄) x v=_
      rw [diff.mfderiv]
      rfl
    let w:=knActualOriginalSectionPrimitiveCLM (H.g x) (T x) (dt x) δ
    let A:=fun v:TVec x=>v-w v • T x
    have tim:dt x (T x)=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss z
    have safe:0<1+H.g x (T x) (T x):=by
      have gap:=(kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx).1
      change 0<1- -((D.a⁻¹)^2*H.g x (H.T x) (H.T x)) at gap
      change 0<1+H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)
      rw [(H.g x (D.a⁻¹ • H.T x)).map_smul,(H.g x).map_smul]
      change 0<1+D.a⁻¹*(D.a⁻¹*H.g x (H.T x) (H.T x))
      nlinarith only [gap]
    have regw(v:TVec x):w v=(1-δ)*dt x v:=by
      change -(δ/(1+H.g x (T x) (T x)))*H.g x (T x) v+(1-δ/(1+H.g x (T x) (T x)))*dt x v=_
      have relation : H.g x (T x) v = H.g x (T x) (T x)*dt x v := ((stat x hx).2.2.2 v).1
      rw [relation]
      have alg (g c D : ℝ) (pos : 1+g ≠ 0) :
          -(D/(1+g))*(g*c)+(1-D/(1+g))*c=(1-D)*c := by
        field_simp [pos] <;> ring
      exact alg _ _ _ safe.ne'
    have td(v:TVec x):dt x (A v)=δ*dt x v:=by
      change dt x (v-w v • T x)=_
      rw [map_sub,map_smul,smul_eq_mul,tim,mul_one,regw]
      ring
    have pdA(v:TVec x):dp (A v)=dp v-(1-δ)*dt x v*dp (T x):=by
      change dp (v-w v • T x)=_
      rw [map_sub,map_smul,smul_eq_mul,regw]
    refine ⟨pn,by change (1+(p₄ x)⁻¹)⁻¹=_;rw [pn],diff.mdifferentiableAt,?_⟩
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have e:knActualIntrinsicComplexPairRead (rot x,dualrot x) u v=
        (β:ℂ)*(U x/star (U x))*knActualIntrinsicComplexPairRead (B x) (A u) (A v):=
      ((inv x hx).2.2.2.2.2.2.2 u v).2.2.1
    rw [beta,Complex.ofReal_one,uRat,one_mul,one_mul] at e
    have real:rot x u v=(B x).1 (A u) (A v):=congrArg Complex.re e
    rw [real]
    have rb : (B x).1 (A u) (A v)=dp (A u)*dt x (A v)-dt x (A u)*dp (A v) :=
      (rows x hx).2.2.1 (A u) (A v)
    rw [rb]
    change dp (A u)*dt x (A v)-dt x (A u)*dp (A v)=df u*dt x v-dt x u*df v
    rw [pdA,pdA,td,td,deriv,deriv]
    ring
  intro z q
  let x:=z.val
  obtain ⟨pn,j,fd,purity⟩:=pure x z.property
  have dual:actualOrientedDual D.orientation H.g rot x=actualOrientedDual D.orientation H.g seed x:=by
    let e:=extChartAt STModel x
    have back:e.symm (e x)=x:=e.left_inv (mem_extChartAt_source x)
    have cm:coordTensor rot x (e x)=coordTensor seed x (e x):=by
      ext i k
      change rot (e.symm (e x)) _ _=seed (e.symm (e x)) _ _
      rw [(pure (e.symm (e x)) (back.symm ▸ z.property)).2.2.2]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [actualOrientedDual_eval,actualOrientedDual_eval,cm]
  refine ⟨pn,j,fd,?_⟩
  intro u v
  have h:=kn_actual_the_inverse_of_the_true_ADM_duality_angle_recovers_the_original_Maxwell_field_and_its_same_oriented_Hodge_on_all_physical_tangents_at_every_original_DOC_event H D.orientation θ x z.property u v
  change knActualIntrinsicComplexPairRead (H.F x,W x) u v=
     (Complex.mk (Real.cos θ) (-Real.sin θ))*knActualIntrinsicComplexPairRead (rot x,actualOrientedDual D.orientation H.g rot x) u v at h
  rw [invphase,dual,purity] at h
  exact h

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_real_Dirac_slot_per_original_orbit_and_its_same_signed_ADM_charge_ratio_fix_the_exact_constant_norm_of_the_original_Killing_shift_and_axial_potential_and_both_branches
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_double_zero_branch_of_one_genuine_original_Dirac_Gauss_equality_has_the_full_conformastatic_original_metric_with_the_literal_Majumdar_Papapetrou_harmonic_scale_on_all_DOC_tangents
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_double_zero_original_Dirac_branch_gives_the_full_original_Faraday_and_its_marked_Hodge_as_one_dyonic_rotation_of_the_actual_differential_of_the_inverse_MP_scale_wedged_with_the_same_DOC_clock
