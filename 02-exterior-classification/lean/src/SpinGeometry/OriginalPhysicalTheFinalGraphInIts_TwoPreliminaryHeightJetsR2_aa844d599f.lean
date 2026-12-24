import C30RSeatSpin.OriginalPhysicalTheSameRawADMRadiiCarryTheWeightedOpticalMetricAndHeightJetsToOneUniformIntrinsicCurvatureR3
import C30RSeatSpin.OriginalPhysicalTheOneUnscaledHarmonicADMReceiptPaysTheCompleteWeightedOpticalBackgroundSlopeAndShiftR2
import _native_ldh_flux_15.C30RSeatFluxActualGraphAndOneCorrectedSeedPayTheWholeOutgoingRimR4
import integration_tod3.SpinActualOuterScaledMetricFrameBounds

/-! The original ADM far tail of the final graph now pays its full
intrinsic scalar curvature price. Its native second height jet is
sufficient; the ordinary original r-weighted inverse and all original
coefficients are supplied from the same physical receipts. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 RestHarmonic RestNewton SpinClifford
open SpinEnd SpinRegularization SpinWeak PairedGeometry Recovery ChartCovariance SwitchedFlux SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem same_finite_ADM_family_pure_degree_pays_all_two_raw_words
    {J : Type*} [Fintype J] (F : J→SpaceModel→ℝ) (d : ℕ)
    (P : ∀ j,actualOuterAllCartesianWeightedRates (F j) d actualOuterPureWeight) :
    ∃ R≥1,∃ B≥0,∀j (I : List Ix3),I.length≤2→∀x : SpaceModel,R<‖x‖→
      ‖x‖^(d+I.length)*|actualGraphIteratedAxisDerivative I (F j) x|≤B := by
  classical
  let L := J×(Σ h : Fin 3,Fin h.val→Ix3)
  let W : L→List Ix3 := fun i=>List.ofFn i.2.2
  have A (i : L) := P i.1 (W i)
  choose r r1 a a0 b using A
  let R := 1+∑i : L,r i
  let B := ∑i : L,a i
  have rr (i : L) : 0≤r i := zero_le_one.trans (r1 i)
  refine ⟨R,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>rr i)),B,
    Finset.sum_nonneg (fun i _=>a0 i),fun j I I2 x hx=>?_⟩
  let i : L := (j,⟨⟨I.length,Nat.lt_succ_of_le I2⟩,I.get⟩)
  have wi : W i=I := List.ofFn_get I
  have rR : r i≤R := (Finset.single_le_sum (fun i _=>rr i) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  have xp : 0<‖x‖ := zero_lt_one.trans ((r1 i).trans_lt (rR.trans_lt hx))
  have e := b i x (rR.trans_lt hx)
  change |restTrueCartesianIterated (W i) (F j) x|≤a i*1/‖x‖^((W i).length+d) at e
  rw [wi,mul_one,actualOuter_rest_original_cartesian_words_are_same_words,Nat.add_comm I.length d] at e
  rw [mul_comm]
  exact ((le_div_iff₀ (pow_pos xp _)).mp e).trans (Finset.single_le_sum (fun i _=>a0 i) (Finset.mem_univ i))

private theorem two_real_heights_prices_pay_the_same_natural_powers
    (v : SpaceModel→ℝ) (u : RestActualExteriorFirstJetRate v (1/2:ℝ))
    (R B : ℝ) (Bp : 0≤B)
    (D : ∀x : SpaceModel,R<‖x‖→∀i j : Ix3,
      |actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x|≤B*‖x‖^(-(5/2:ℝ)+1/24)) :
    ∃ S≥1,∃ K≥0,∀ (I : List Ix3),1≤I.length→I.length≤2→∀x : SpaceModel,S<‖x‖→
      ‖x‖^I.length*|actualGraphIteratedAxisDerivative I v x|≤K := by
  obtain ⟨T,A,A0,_,first⟩ := u
  let S := max 1 (max R T)
  let K := max A B
  refine ⟨S,le_max_left _ _,K,A0.trans (le_max_left _ _),fun I n1 n2 x hx=>?_⟩
  have r1 : 1≤‖x‖ := (le_max_left 1 _).trans hx.le
  have rp : 0<‖x‖ := zero_lt_one.trans_le r1
  have cx (j : ℕ) : ‖x‖^j*‖x‖^(-(j:ℝ))=1 := by
    rw [←Real.rpow_natCast,←Real.rpow_add rp,add_neg_cancel,Real.rpow_zero]
  have pay {j : ℕ} {F k d : ℝ} (k0 : 0≤k) (Bnd : |F|≤k*‖x‖^d)
      (dle : d≤ -(j:ℝ)) :
      ‖x‖^j*|F|≤k := by
    calc
      _≤‖x‖^j*(k*‖x‖^(-(j:ℝ))) := mul_le_mul_of_nonneg_left
        (Bnd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 dle) k0))
        (pow_nonneg rp.le _)
      _=k*(‖x‖^j*‖x‖^(-(j:ℝ))) := by ring
      _=k := by rw [cx,mul_one]
  cases I with
  | nil => simp at n1
  | cons i I =>
    cases I with
    | nil =>
      change ‖x‖^1*|graphDir (endUnitAxis i) v x|≤K
      exact (pay (j:=1) A0 (first x (((le_max_right R T).trans (le_max_right 1 _)).trans_lt hx) i)
        (by norm_num)).trans (le_max_left _ _)
    | cons j I =>
      cases I with
      | nil =>
        change ‖x‖^2*|actualGraphAxisDerivative i (graphDir (endUnitAxis j) v) x|≤K
        exact (pay (j:=2) Bp (D x (((le_max_left R T).trans (le_max_right 1 _)).trans_lt hx) j i)
          (by norm_num)).trans (le_max_right _ _)
      | cons k I =>
        simp only [List.length_cons] at n2
        omega

private theorem same_normalized_real_ADM_Gram_inverse_is_bounded_with_its_original_radius
    (h : SpatialCov2) (Λ : SpaceModel→ℝ) (m : ℝ) (m0 : 0<m)
    (bound : ∀ᶠ x in (Filter.comap (fun z : SpaceModel=>‖z‖) atTop),
      0<Λ x ∧ IsUnit (h x).det)
    (lim : Tendsto (fun y=>nativeSpinConformalMetric h Λ y)
      (Filter.comap (fun z : SpaceModel=>‖z‖) atTop) (𝓝 actualSpinIdentitySlots))
    (cal : Tendsto (fun y=>Λ y/‖y‖)
      (Filter.comap (fun z : SpaceModel=>‖z‖) atTop) (𝓝 m⁻¹)) :
    ∃ R≥1,∃ B≥0,∀x : SpaceModel,R<‖x‖→∀i j,|((‖x‖^2 • h x)⁻¹) i j|≤B := by
  let l := Filter.comap (fun z : SpaceModel=>‖z‖) atTop
  have far : Tendsto (fun z : SpaceModel=>‖z‖) l atTop := tendsto_comap
  have H : Tendsto (fun y=>Λ y^2 • h y) l (𝓝 (1:SpinRealMatrix)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp lim) i)) j
  let G := fun y=>Λ y^2 • h y
  let J := (m⁻¹)^2+1
  have J0 : 0≤J := by dsimp only [J];positivity
  have Ji : ∀ᶠ x in l,(Λ x/‖x‖)^2≤J := (cal.pow 2).eventually_le_const (lt_add_one _)
  have Hi : Tendsto (fun x=>(G x)⁻¹) l (𝓝 (1:SpinRealMatrix)) :=
    actual_spin_outer_scaled_inverse_tends_identity G H
  have caps (i j : Ix3) : ∀ᶠ x in l,|(G x)⁻¹ i j|≤2 := by
    have slot := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp Hi) i)) j
    apply slot.abs.eventually_le_const
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  have count : ∀ᶠ x in l,∀i j,|(G x)⁻¹ i j|≤2 :=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (caps i))
  have both : ∀ᶠx in l,∀i j,|((‖x‖^2 • h x)⁻¹) i j|≤2*J := by
    filter_upwards [far.eventually_gt_atTop (0:ℝ),bound,Ji,count] with x rp hx hj hInv
    intro i j
    let q := (‖x‖/Λ x)^2
    have qp : 0<q := sq_pos_of_pos (div_pos rp hx.1)
    have ug : IsUnit (G x).det := by
      change IsUnit (Λ x^2 • h x).det
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hx.1.ne'))).mul hx.2
    have e : ‖x‖^2 • h x=q • G x := by
      change ‖x‖^2 • h x=(‖x‖/Λ x)^2 • (Λ x^2 • h x)
      have n : (‖x‖/Λ x)^2*Λ x^2=‖x‖^2 := by
        rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hx.1.ne')]
      rw [smul_smul,n]
    have w : (‖x‖^2 • h x)⁻¹=q⁻¹ • (G x)⁻¹ := by
      rw [e]
      exact Matrix.inv_smul' (A:=G x) (Units.mk0 q qp.ne') ug
    have qi : q⁻¹=(Λ x/‖x‖)^2 := by dsimp only [q];rw [←inv_pow,inv_div]
    rw [w,qi,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hj (hInv i j) (abs_nonneg _) J0).trans_eq (by ring)
  obtain ⟨B,Bfar,xB⟩ := Filter.mem_comap.mp both
  obtain ⟨R,xR⟩ := eventually_atTop.mp Bfar
  exact ⟨max R 1,le_max_right _ _,2*J,by positivity,
    fun x hx=>xB (xR ‖x‖ ((le_max_left _ _).trans hx.le))⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 25000000 in
theorem the_actual_final_section_on_its_one_original_harmonic_ADM_mark_has_uniform_true_intrinsic_curvature_with_its_own_two_preliminary_height_jets
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<D.sameADMMass)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (φ : ℝ)
    (P : OrbitSpace H.flow H.outside→ActualPairSlot) (K : OrbitSpace H.flow H.outside→M3)
    (Ef X db : OrbitSpace H.flow H.outside→V3) (b : OrbitSpace H.flow H.outside→ℝ)
    (η : (x : M)→TVec x)
    (book : ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C φ q (P q) (K q) (Ef q) (X q) (db q) (b q))
    (R₀ : ℝ) (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (dom : k.target={y | R₀<‖y‖}) (cofinal : D.productRadius≤R₀)
    (cut : ∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let u := fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vInf
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀w:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p w)=0) →
    (∀p,0<N p) → (∀p,(P p).n=N p) →
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀ y : SpaceModel,RPre<‖y‖ →
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤
        APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    let g := originalSelectedHarmonicMetric C k
    ∃ R≥R₀,∃ B≥0,
      (∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) {y | R<‖y‖}) ∧
      (∀ y : SpaceModel,R<‖y‖→(∀i j,g y i j=g y j i) ∧
        ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (g y) w) ∧
      ∀x : SpaceModel,R<‖x‖→|actualNativeFullScalarCurvature g x|≤B := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N u kc ki ss ce ci hs hp unit orth np nslot us uj src g
  let F := D.A.toPhysicalChart
  let Z := restTimeWrittenSlice τ
  let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let U := actualWeakErnstU (fun y=>F.ernst ψ (Z y))
  let f := fun y=> -(F.metric (Z y) 0 0)
  let q := fun y=>1+F.metric (Z y) 0 0
  let Λ := fun y=>Real.sqrt (f y/Complex.normSq (U y))
  let γ := fun y=>restActualPhysicalOrbitMetric F.metric (Z y)
  let θ := fun y=>restActualPhysicalOrbitShift F.metric (Z y)
  let a : SpatialCov2 := fun y i j=>γ y i j/(Λ y)^2
  let c := fun y=>f y/(q y*Λ y)
  let V := fun z=>(-(Λ z)⁻¹) • (fun i : Ix3=>met (κ (k.symm z)) (D.a⁻¹ • H.T (κ (k.symm z)))
    (mfderiv NativeSpaceModel STModel (κ∘k.symm) z (endUnitAxis i)))
  let l := Filter.comap (fun z : SpaceModel=>‖z‖) atTop
  have far : Tendsto (fun z : SpaceModel=>‖z‖) l atTop := tendsto_comap
  have mark := the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart
    H D k cofinal dom cut kc ki
  obtain ⟨R1,r1,R1p,R1c,pos,ap,cp,tp⟩ :=
    the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift H τ D mp
  let Q := max R1 R₀
  have site (y : SpaceModel) (hy : Q<‖y‖) : y∈k.target := by
    rw [dom];exact (le_max_right _ _).trans_lt hy
  have qR : 1≤Q := r1.trans (le_max_left _ _)
  have qP : D.productRadius≤Q := R1p.trans (le_max_left _ _)
  have qC : D.cutRadius≤Q := R1c.trans (le_max_left _ _)
  have gram (y : SpaceModel) (hy : y∈k.target) :
      (∀i j,g y i j=g y j i) ∧ ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (g y) w := by
    let p := k.symm y
    have e := (C.chart p).map_source (C.memSource p)
    have j := the_actual_selected_metric_mark_has_nonsingular_jacobian_without_any_orientation_input
      H D mark C y hy (ce p) (ci p)
    exact true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart
      (C.metric p (C.chart p p)) (originalSelectedHarmonicJacobian C k y) (hs p _ e) (hp p _ e) j
  let tilt := the_true_final_optical_tilt_is_the_derivative_of_its_own_original_harmonic_height_plus_the_physical_shift
    H D σ sec mark cut Q vInf qC qP ss
  have literal (y : SpaceModel) (hy : Q<‖y‖) (i j : Ix3) :
      g y i j=a y i j-(c y*(normCutSpatialPartial u y i+θ y i))*
        (c y*(normCutSpatialPartial u y j+θ y j)) := by
    let p := k.symm y
    have h := (C.chart p).map_source (C.memSource p)
    have fy := pos y ((le_max_left _ _).trans_lt hy)
    have rank := (the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
      H D σ sec C φ mark cut Q qC qP y (site y hy) hy
      (P p) (K p) (Ef p) (X p) (db p) (b p) 0 η (book p) ss (ce p) (ci p) unit orth np
      (nslot p) (hs p _ h) (hp p _ h) fy.2.2).1 i j
    have v : V y=c y • (fun i=>normCutSpatialPartial u y i+θ y i) :=
      (tilt.2 y (site y hy) hy fy.2.1.ne' fy.2.2).2.2
    change (Λ y)^2*g y i j=γ y i j-(Λ y)^2*V y i*V y j at rank
    rw [v] at rank
    simp only [Pi.smul_apply,smul_eq_mul] at rank
    change g y i j=γ y i j/(Λ y)^2-_
    let vi := c y*(normCutSpatialPartial u y i+θ y i)
    let vj := c y*(normCutSpatialPartial u y j+θ y j)
    have hE : (Λ y)^2*g y i j=γ y i j-(Λ y)^2*vi*vj := rank
    change g y i j=γ y i j/(Λ y)^2-vi*vj
    apply (eq_sub_iff_add_eq).mpr
    apply (eq_div_iff (pow_ne_zero _ fy.2.2.ne')).mpr
    calc
      _=(Λ y)^2*g y i j+(Λ y)^2*vi*vj := by ring
      _=γ y i j := by rw [hE];ring
  obtain ⟨_,_,pay⟩ :=
    the_same_final_height_and_its_true_flat_source_pay_the_marked_ADM_conformal_metric_and_first_jet_before_choosing_any_spinor
      H D mp σ sec C φ P K Ef X db b η book R₀ k dom cofinal cut
      vInf SPre RPre APre Ap nPre kc ki ss ce ci hs hp unit orth np nslot us uj src
  have flat := ((pay (fun x : SpaceModel=>x) far).2 (fun x=>Real.log ‖x‖) (Eventually.of_forall fun _=>rfl)).1
  have lim : Tendsto (fun y=>Λ y/‖y‖) l (𝓝 D.sameADMMass⁻¹) :=
    original_measured_lapse_calibration H τ D mp (fun y : SpaceModel=>y) far
  have positiveUnit : ∀ᶠ y in l,0<Λ y ∧ IsUnit (g y).det := by
    filter_upwards [far.eventually_gt_atTop Q] with y hy
    have pr := gram y (site y hy)
    exact ⟨(pos y ((le_max_left _ _).trans_lt hy)).2.2,actual_native_spin_h_det_unit _ pr.1 pr.2⟩
  obtain ⟨Ri,ri,Bi,bi,inverse⟩ :=
    same_normalized_real_ADM_Gram_inverse_is_bounded_with_its_original_radius g Λ D.sameADMMass mp positiveUnit flat lim
  obtain ⟨Ra,ra,Ba,ba,arate⟩ :=
    same_finite_ADM_family_pure_degree_pays_all_two_raw_words
      (fun ij : Ix3×Ix3=>fun y=>a y ij.1 ij.2) 2 (fun ij=>(ap ij.1 ij.2).2)
  obtain ⟨Rt,rt,Bt,bt,trate⟩ :=
    same_finite_ADM_family_pure_degree_pays_all_two_raw_words (fun i=>fun y=>θ y i) 1 (fun i=>(tp i).2)
  obtain ⟨Rc,rc,Bc,bc,crate⟩ :=
    same_finite_ADM_family_pure_degree_pays_all_two_raw_words (fun _ : Unit=>c) 0 (fun _=>cp.2)
  obtain ⟨Rv,rv,Bv,bv,vrate⟩ :=
    two_real_heights_prices_pay_the_same_natural_powers u uj RPre APre Ap (fun x hx=>(src x hx).2)
  let R := max (max Q Ri) (max (max Ra Rt) (max Rc Rv))
  let O := restActualExteriorOpen R
  let B := max (max Bi Bv) (max (max Ba Bt) Bc)
  have ql : Q≤R := (le_max_left _ _).trans (le_max_left _ _)
  have il : Ri≤R := (le_max_right _ _).trans (le_max_left _ _)
  have al : Ra≤R := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have tl : Rt≤R := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have cl : Rc≤R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have vl : Rv≤R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cq : R1≤R := (le_max_left _ _).trans ql
  have Rpos : 1≤R := qR.trans ql
  have as (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>a y i j) O := (ap i j).1.mono (fun _ hx=>cq.trans_lt hx)
  have ts (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>θ y i) O := (tp i).1.mono (fun _ hx=>cq.trans_lt hx)
  have cs : ContDiffOn ℝ ∞ c O := cp.1.mono (fun _ hx=>cq.trans_lt hx)
  have vs : ContDiffOn ℝ ∞ u O := tilt.1.mono (fun y hy=>site y (ql.trans_lt hy))
  have bs (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>c y*(normCutSpatialPartial u y i+θ y i)) O :=
    cs.mul ((rest_actual_axis_ContDiffOn_all O (rest_actual_exterior_isOpen R) u vs i).add (ts i))
  have gs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>g y i j) O :=
    ((as i j).sub ((bs i).mul (bs j))).congr (fun y hy=>literal y (ql.trans_lt hy) i j)
  obtain ⟨Mcurv,M0,Hcurv⟩ :=
    the_same_raw_optical_graph_and_weighted_native_two_jets_give_uniform_full_scalar_curvature_on_the_true_harmonic_ADM_tail
      g a θ u c R B Rpos (bi.trans ((le_max_left _ _).trans (le_max_left _ _))) gs as ts vs cs
      (fun y hy=>(gram y (site y (ql.trans_lt hy))).1) (fun y hy=>(gram y (site y (ql.trans_lt hy))).2)
      (fun y hy=>literal y (ql.trans_lt hy))
      (fun y hy i j=>(inverse y (il.trans_lt hy) i j).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (fun y hy i j I I2=>(arate (i,j) I I2 y (al.trans_lt hy)).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      (fun y hy i I I2=>(trate i I I2 y (tl.trans_lt hy)).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      (fun y hy I I1 I2=>(vrate I I1 I2 y (vl.trans_lt hy)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (fun y hy I I2=>(by simpa only [zero_add] using crate () I I2 y (cl.trans_lt hy) :
        ‖y‖^I.length*|actualGraphIteratedAxisDerivative I c y|≤Bc).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  let S := max R₀ (2*R)
  have RS : R≤S := (by linarith only [Rpos] : R≤2*R).trans (le_max_right _ _)
  refine ⟨S,le_max_left _ _,Mcurv,M0,fun i j=>(gs i j).mono (fun _ hy=>RS.trans_lt hy),
    fun x hx=>gram x (site x (ql.trans_lt (RS.trans_lt hx))),fun x hx=>Hcurv x ((le_max_right _ _).trans_lt hx)⟩

#print axioms the_actual_final_section_on_its_one_original_harmonic_ADM_mark_has_uniform_true_intrinsic_curvature_with_its_own_two_preliminary_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
