import C30RSeatSpin.OriginalPhysicalOneCommonSmoothCoefficientOnItsGradedNativeADMSlotsOwnsItsTrueWeightedCartesianJetsR2
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_ERNST_U_MAXWELL_ALL_ORIGINAL_CARTESIAN_WORDS_R3
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_COMPLEX_ERNST_SMOOTH_ON_FAR_END
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_HARMONIC_ORBIT_GAMMA_MONOPOLE_CANCELLATION_R4
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_HARMONIC_ORBIT_THETA_FULL_LOG_WORDS_R3

/-! The raw harmonic ADM receipt itself supplies the background and
slope-factor weights needed for the true induced optical metric.
The charge/twist primitives, original radius, and scale are unchanged. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric Topology Matrix Tod4 RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem pureWords_of_physical_log_monopole
    (f : SpaceModel→ℝ) (μ S : ℝ) (s1 : 1≤S)
    (sm : ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (L : ∀I,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>f x-restActualPureMonopole μ x)) (I.length+2)) :
    actualOuterAllCartesianWeightedRates f 1 actualOuterPureWeight := by
  let p := restActualPureMonopole μ
  let w := fun x=>f x-p x
  have ps : ContDiffOn ℝ ∞ p (restActualExteriorOpen S) := fun x hx=>
    (rest_actual_pole_smooth_on_nonzero μ x (norm_pos_iff.mp (zero_lt_one.trans (s1.trans_lt hx)))).contDiffWithinAt
  have wr : actualOuterAllCartesianWeightedRates w 2 actualOuterLogWeight :=
    (actualOuter_same_remainder_log_rate_conversion _ _).2 L
  have W := actualOuter_same_weighted_word_rate_add_on_end S w p 1 actualOuterPureWeight
    (sm.sub ps) ps (actualOuter_same_log_weight_can_pay_previous_pure_order _ 1 wr)
    (actualOuter_same_pole_has_pure_all_word_rate μ)
  exact actualOuter_same_weighted_word_rate_congr_on_end S _ f 1 actualOuterPureWeight
    (fun x _=>by change f x-p x+p x=f x; ring) W

private theorem original_weighted_value_of_one_log_monopole
    (f : SpaceModel→ℝ) (μ η : ℝ) (η0 : 0<η)
    (L : restActualOrdinaryLogRate (fun x=>f x-restActualPureMonopole μ x) 2) :
    ∃T≥1,∀x : SpaceModel,T<‖x‖→|‖x‖*f x-μ|≤η := by
  obtain ⟨R,C,C0,B⟩ := L
  have e := rest_actual_log_over_radius_zero.const_mul C
  rw [mul_zero] at e
  obtain ⟨S,bs⟩ := eventually_atTop.mp (e.eventually_le_const η0)
  let T := max (max R S) 1
  refine ⟨T,le_max_right _ _,fun x hx=>?_⟩
  let r := ‖x‖
  have rp : 0<r := zero_lt_one.trans ((le_max_right _ _).trans_lt hx)
  have X : R<r := ((le_max_left R S).trans (le_max_left _ _)).trans_lt hx
  have Y : S≤r := ((le_max_right R S).trans (le_max_left _ _)).trans hx.le
  have E : r*f x-μ=r*(f x-restActualPureMonopole μ x) := by
    change r*f x-μ=r*(f x-μ*r⁻¹)
    field_simp [rp.ne']
  rw [E,abs_mul,abs_of_pos rp]
  calc
    _≤r*(C*((1+Real.log r)/r^2)) := mul_le_mul_of_nonneg_left (B x X) rp.le
    _=C*((1+Real.log r)/r) := by field_simp [rp.ne']
    _≤η := bs r Y

private theorem normalized_native_zeroth_slot_of_pure_rate
    (f : SpaceModel→ℝ) (w : ℕ)
    (R : actualOuterAllCartesianWeightedRates f w actualOuterPureWeight) :
    ∃S≥1,∃K≥0,∀x : SpaceModel,S<‖x‖→|‖x‖^w*f x|≤K := by
  obtain ⟨S,S1,K,K0,B⟩ := R []
  refine ⟨S,S1,K,K0,fun x hx=>?_⟩
  have rp : 0<‖x‖ := zero_lt_one.trans (S1.trans_lt hx)
  rw [abs_mul,abs_of_nonneg (pow_nonneg rp.le _),mul_comm]
  apply (le_div_iff₀ (pow_pos rp _)).mp
  simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterPureWeight,mul_one] using B x hx

section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 19000000 in
theorem the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (massPositive : 0<D.sameADMMass) :
    let C := D.A.toPhysicalChart
    let Z := restTimeWrittenSlice τ
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let U := actualWeakErnstU (fun y=>C.ernst ψ (Z y))
    let f := fun y=> -(C.metric (Z y) 0 0)
    let q := fun y=>1+C.metric (Z y) 0 0
    let Λ := fun y=>Real.sqrt (f y/Complex.normSq (U y))
    let a := fun y i j=>restActualPhysicalOrbitMetric C.metric (Z y) i j/(Λ y)^2
    let c := fun y=> f y/(q y*Λ y)
    let θ := fun y=>restActualPhysicalOrbitShift C.metric (Z y)
    ∃ R≥1, D.productRadius≤R ∧ D.cutRadius≤R ∧
      (∀ y∈restActualExteriorOpen R,0<f y ∧ 0<q y ∧ 0<Λ y) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>a y i j) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun y=>a y i j) 2 actualOuterPureWeight) ∧
      (ContDiffOn ℝ ∞ c (restActualExteriorOpen R) ∧ actualOuterAllCartesianWeightedRates c 0 actualOuterPureWeight) ∧
      ∀i,ContDiffOn ℝ ∞ (fun y=>θ y i) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun y=>θ y i) 1 actualOuterPureWeight := by
  intro C Z ψ U f q Λ a c θ
  let μ := D.sameADMMass
  let μδ := μ/2
  have μδp : 0<μδ := half_pos massPositive
  let ur := fun y=>(U y).re
  let ui := fun y=>(U y).im
  let u₂ := fun y=>Complex.normSq (U y)
  have ue (y : SpaceModel) : u₂ y=ur y^2+ui y^2 := by simp only [u₂,ur,ui,Complex.normSq_apply]; ring
  let γ := fun y=>restActualPhysicalOrbitMetric C.metric (Z y)
  let s := max D.cutRadius 0+1
  have s0 : 0<s := by dsimp only [s];have h := le_max_right D.cutRadius 0; linarith only [h]
  have sc : D.cutRadius<s := by
    dsimp only [s]
    have h := le_max_left D.cutRadius 0
    linarith only [h]
  have UL := (actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders H τ D s sc s0)
  have Us := (actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end H τ D).1
  have qState : (C.state τ (.inl (0,0)))=q := by
    funext y
    change C.metric (Z y) 0 0-originalRestFlatMetric 0 0=1+C.metric (Z y) 0 0
    have flat : originalRestFlatMetric 0 0= -1 := by norm_num [originalRestFlatMetric]
    rw [flat];ring
  have massEq : D.critical.coefficient (.inl (0,0))=2*μ := by
    dsimp only [μ,RestActualOriginalPhysicalEndReceipt.sameADMMass]
    ring
  have qLog : ∀I,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun y=>q y-restActualPureMonopole (2*μ) y)) (I.length+2) := by
    intro I
    rw [←qState,←massEq]
    exact rest_actual_same_critical_field_has_full_log_expansion D.critical D.cutDomain (.inl (0,0)) I
  have qRate : actualOuterAllCartesianWeightedRates q 1 actualOuterPureWeight := by
    rw [←qState]
    exact (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates D.critical D.cutDomain).1 (.inl (0,0))
  obtain ⟨Tq,Tq1,hq⟩ := original_weighted_value_of_one_log_monopole q (2*μ) μδ μδp (qLog [])
  obtain ⟨Tu,Tu1,hu⟩ := original_weighted_value_of_one_log_monopole ur μ μδ μδp (UL.1 [])
  obtain ⟨T0,T01,B0,B0p,h0⟩ := normalized_native_zeroth_slot_of_pure_rate q 1 qRate
  let R := max (max D.productRadius D.cutRadius) (max (max Tq Tu) (max T0 (2*B0)))
  let O := restActualExteriorOpen R
  have r5 : Tq≤R := (le_max_left _ _).trans ((le_max_left (max Tq Tu) _).trans (le_max_right _ _))
  have r6 : Tu≤R := (le_max_right _ _).trans ((le_max_left (max Tq Tu) _).trans (le_max_right _ _))
  have r7 : T0≤R := (le_max_left _ _).trans ((le_max_right (max Tq Tu) _).trans (le_max_right _ _))
  have r8 : 2*B0≤R := (le_max_right _ _).trans ((le_max_right (max Tq Tu) _).trans (le_max_right _ _))
  have R1 : 1≤R := Tq1.trans r5
  have Rp : D.productRadius≤R := (le_max_left _ _).trans (le_max_left _ _)
  have Rc : D.cutRadius≤R := (le_max_right _ _).trans (le_max_left _ _)
  have tail (x : SpaceModel) (hx : x∈O) : Z x∈D.V := D.cutDomain x (Rc.trans_lt hx)
  have positive (x : SpaceModel) (hx : x∈O) :
      0<‖x‖ ∧ μδ≤‖x‖*ur x ∧ μδ≤‖x‖*q x ∧ (1/2:ℝ)≤f x := by
    have rr : 0<‖x‖ := zero_lt_one.trans (R1.trans_lt hx)
    have U := (abs_le.mp (hu x (r6.trans_lt hx))).1
    have Q := (abs_le.mp (hq x (r5.trans_lt hx))).1
    have bs : |‖x‖*q x|≤B0 := by simpa only [pow_one] using h0 x (r7.trans_lt hx)
    have b := (abs_le.mp bs).2
    have fr : q x≤1/2 := by
      by_contra! h
      have v := mul_lt_mul_of_pos_left h rr
      have e := r8.trans hx.le
      nlinarith only [v,b,e]
    have ff : f x=1-q x := by dsimp only [f,q];ring
    refine ⟨rr,?_,?_,?_⟩
    · dsimp only [μδ] at *
      linarith only [U]
    · dsimp only [μδ] at *
      linarith only [Q,massPositive]
    · rw [ff];linarith only [fr]
  have urp (x : SpaceModel) (hx : x∈O) : 0<ur x :=
    (mul_pos_iff_of_pos_left (positive x hx).1).mp (μδp.trans_le (positive x hx).2.1)
  have qp (x : SpaceModel) (hx : x∈O) : 0<q x :=
    (mul_pos_iff_of_pos_left (positive x hx).1).mp (μδp.trans_le (positive x hx).2.2.1)
  have fp (x : SpaceModel) (hx : x∈O) : 0<f x :=
    (by norm_num : (0:ℝ)<1/2).trans_le (positive x hx).2.2.2
  have up (x : SpaceModel) (hx : x∈O) : 0<u₂ x := by
    rw [ue];exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (urp x hx)) (sq_nonneg _)
  have lp (x : SpaceModel) (hx : x∈O) : 0<Λ x := Real.sqrt_pos.mpr (div_pos (fp x hx) (up x hx))
  have leq (x : SpaceModel) (hx : x∈O) : (Λ x)^2=f x/u₂ x :=
    Real.sq_sqrt (div_nonneg (fp x hx).le (up x hx).le)
  have Zs : ContDiffOn ℝ ∞ Z O := (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion τ).contDiffOn
  have gs (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>C.metric (Z y) i j) O :=
    (C.metricSmooth i j).comp Zs tail
  have fs : ContDiffOn ℝ ∞ f O := (gs 0 0).neg
  have qs : ContDiffOn ℝ ∞ q O := contDiffOn_const.add (gs 0 0)
  have urs : ContDiffOn ℝ ∞ ur O :=
    Complex.reCLM.contDiff.comp_contDiffOn (Us.mono (fun x hx=>Rp.trans_lt hx))
  have uis : ContDiffOn ℝ ∞ ui O :=
    Complex.imCLM.contDiff.comp_contDiffOn (Us.mono (fun x hx=>Rp.trans_lt hx))
  have u₂s : ContDiffOn ℝ ∞ u₂ O :=
    ((urs.pow 2).add (uis.pow 2)).congr (fun x _=>ue x)
  have ls : ContDiffOn ℝ ∞ Λ O :=
    (fs.div u₂s (fun x hx=>(up x hx).ne')).sqrt (fun x hx=>(div_pos (fp x hx) (up x hx)).ne')
  have gamS (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>γ y i j) O :=
    (fs.mul (gs i.succ j.succ)).add ((gs 0 i.succ).mul (gs 0 j.succ))
  have as (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>a y i j) O :=
    (gamS i j).div (ls.pow 2) (fun x hx=>pow_ne_zero _ (lp x hx).ne')
  have cs : ContDiffOn ℝ ∞ c O :=
    fs.div (qs.mul ls) (fun x hx=>mul_ne_zero (qp x hx).ne' (lp x hx).ne')
  have ts (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>θ y i) O :=
    (gs 0 i.succ).neg.div fs (fun x hx=>(fp x hx).ne')
  have urR : actualOuterAllCartesianWeightedRates ur 1 actualOuterPureWeight :=
    pureWords_of_physical_log_monopole ur μ R R1 urs UL.1
  have uiR : actualOuterAllCartesianWeightedRates ui 1 actualOuterPureWeight :=
    actualOuter_same_log_weight_can_pay_previous_pure_order _ 1
      ((actualOuter_same_remainder_log_rate_conversion _ _).2 UL.2.1)
  have fR : actualOuterAllCartesianWeightedRates f 0 actualOuterPureWeight :=
    actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>1-q x) f 0 _
      (fun x _=>by dsimp only [q,f];ring)
      (actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end R _ _ 0 _ contDiffOn_const qs
        (actualOuter_same_constant_has_pure_order_zero 1)
        (actualOuter_same_pure_weight_can_weaken_order q 0 1 (by decide) qRate))
  have γR (i j : Ix3) : actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight := by
    let d := originalRestFlatMetric i.succ j.succ
    let g := fun x=>γ x i j-d
    have gr : actualOuterAllCartesianWeightedRates g 1 actualOuterPureWeight :=
      actualOuter_same_log_weight_can_pay_previous_pure_order g 1
        (actualOuter_same_original_harmonic_orbit_metric_flat_defect_has_all_log_words D.critical D.cutDomain i j)
    exact actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>g x+d) _ 0 _
      (fun x _=>by dsimp only [g];ring)
      (actualOuter_same_weighted_word_rate_add_on_end R g (fun _=>d) 0 _ ((gamS i j).sub contDiffOn_const)
        contDiffOn_const (actualOuter_same_pure_weight_can_weaken_order g 0 1 (by decide) gr)
        (actualOuter_same_constant_has_pure_order_zero d))
  have out (i j : Ix3) :
      actualOuterAllCartesianWeightedRates (fun y=>a y i j) 2 actualOuterPureWeight ∧
      actualOuterAllCartesianWeightedRates c 0 actualOuterPureWeight := by
    let p : SpaceModel→Fin 5→ℝ := fun y=>![ur y,ui y,q y,f y,γ y i j]
    let w : Fin 5→ℕ := ![1,1,1,0,0]
    have pS (k : Fin 5) : ContDiffOn ℝ ∞ (fun y=>p y k) O := by
      fin_cases k
      · exact urs
      · exact uis
      · exact qs
      · exact fs
      · exact gamS i j
    have rP (k : Fin 5) : actualOuterAllCartesianWeightedRates (fun y=>p y k) (w k) actualOuterPureWeight := by
      fin_cases k
      · exact urR
      · exact uiR
      · exact qRate
      · exact fR
      · exact γR i j
    classical
    have slots (k : Fin 5) := normalized_native_zeroth_slot_of_pure_rate (fun y=>p y k) (w k) (rP k)
    choose T T1 B Bp HB using slots
    let R' := R+∑k,T k
    let b := ∑k,B k
    have RR' : R≤R' := le_add_of_nonneg_right (Finset.sum_nonneg fun k _=>zero_le_one.trans (T1 k))
    have tr (k : Fin 5) : T k≤R' :=
      (Finset.single_le_sum (fun k _=>zero_le_one.trans (T1 k)) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (zero_le_one.trans R1))
    have Bn : 0≤b := Finset.sum_nonneg fun k _=>Bp k
    let X := Fin 5→ℝ
    let V : Set X := {z | 0<z 0 ∧ 0<z 2 ∧ 0<z 3}
    let d := min μδ (1/2)
    have dp : 0<d := lt_min μδp (by norm_num)
    let K : Set X := closedBall (0:X) b ∩ {z | d≤z 0} ∩ {z | d≤z 2} ∩ {z | d≤z 3}
    let slot (k : Fin 5) : X→L[ℝ]ℝ := ContinuousLinearMap.proj k
    have Vo : IsOpen V := (isOpen_lt continuous_const (slot 0).continuous).inter
      ((isOpen_lt continuous_const (slot 2).continuous).inter (isOpen_lt continuous_const (slot 3).continuous))
    have Kc : IsCompact K := (((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (slot 0).continuous)).inter_right
      (isClosed_le continuous_const (slot 2).continuous)).inter_right
      (isClosed_le continuous_const (slot 3).continuous)
    have KV : K⊆V := fun z hz=>⟨dp.trans_le hz.1.1.2,dp.trans_le hz.1.2,dp.trans_le hz.2⟩
    have val (x : SpaceModel) (hx : x∈restActualExteriorOpen R') :
        (fun k=>‖x‖^(w k)*p x k)∈K := by
      have h := positive x (RR'.trans_lt hx)
      refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
      · rw [mem_closedBall,dist_zero_right]
        apply (pi_norm_le_iff_of_nonneg Bn).mpr
        intro k
        rw [Real.norm_eq_abs]
        exact (HB k x ((tr k).trans_lt hx)).trans (Finset.single_le_sum (fun j _=>Bp j) (Finset.mem_univ k))
      · change d≤‖x‖^1*ur x
        rw [pow_one]
        exact (min_le_left _ _).trans h.2.1
      · change d≤‖x‖^1*q x
        rw [pow_one]
        exact (min_le_left _ _).trans h.2.2.1
      · change d≤‖x‖^0*f x
        rw [pow_zero,one_mul]
        exact (min_le_right _ _).trans h.2.2.2
    let g₁ : X→ℝ := fun z=>(z 0 ^2+z 1 ^2)*z 4/z 3
    let g₂ : X→ℝ := fun z=>Real.sqrt (z 3*(z 0 ^2+z 1 ^2))/z 2
    have regular (k : Fin 5) : ContDiffOn ℝ ∞ (fun z : X=>z k) V := (slot k).contDiff.contDiffOn
    have sumS : ContDiffOn ℝ ∞ (fun z : X=>z 0 ^2+z 1 ^2) V := ((regular 0).pow 2).add ((regular 1).pow 2)
    have gs₁ : ContDiffOn ℝ ∞ g₁ V :=
      (sumS.mul (regular 4)).div (regular 3) (fun z hz=>hz.2.2.ne')
    have gs₂ : ContDiffOn ℝ ∞ g₂ V := (((regular 3).mul sumS).sqrt (fun z hz=>
      (mul_pos hz.2.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hz.1) (sq_nonneg _))).ne')).div
      (regular 2) (fun z hz=>hz.2.1.ne')
    refine ⟨the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
      p w (fun y=>a y i j) R' (R1.trans RR') 2 (fun k=>(pS k).mono (fun _ hx=>RR'.trans_lt hx))
      rP g₁ V K Vo Kc KV gs₁ val ?_ ((as i j).mono (fun _ hx=>RR'.trans_lt hx)),
      the_same_smooth_ADM_coefficient_on_its_graded_physical_columns_has_the_true_weighted_orders_in_all_original_cartesian_words
        p w c R' (R1.trans RR') 0 (fun k=>(pS k).mono (fun _ hx=>RR'.trans_lt hx))
        rP g₂ V K Vo Kc KV gs₂ val ?_ (cs.mono (fun _ hx=>RR'.trans_lt hx))⟩
    · intro x hx z hz
      have Z : z∈O := RR'.trans_lt hz
      change ((‖x‖^1*ur z)^2+(‖x‖^1*ui z)^2)*(‖x‖^0*γ z i j)/(‖x‖^0*f z)=
        ‖x‖^2*(γ z i j/(Λ z)^2)
      rw [pow_one,pow_zero,one_mul,one_mul,leq z Z,ue]
      field_simp [(fp z Z).ne']
      <;> ring
    · intro x hx z hz
      have X : x∈O := RR'.trans_lt hx
      have Z : z∈O := RR'.trans_lt hz
      have rr := (positive x X).1
      change Real.sqrt ((‖x‖^0*f z)*((‖x‖^1*ur z)^2+(‖x‖^1*ui z)^2))/(‖x‖^1*q z)=
        ‖x‖^0*(f z/(q z*Λ z))
      simp only [pow_zero,pow_one,one_mul]
      have eq : f z*((‖x‖*ur z)^2+(‖x‖*ui z)^2)=‖x‖^2*(f z*u₂ z) := by rw [ue];ring
      rw [eq,Real.sqrt_mul (sq_nonneg ‖x‖),Real.sqrt_sq rr.le]
      have L : Real.sqrt (f z*u₂ z)=Λ z*u₂ z := by
        have a₂ := Real.sq_sqrt (mul_nonneg (fp z Z).le (up z Z).le)
        have b₂ : (Λ z*u₂ z)^2=f z*u₂ z := by
          rw [mul_pow,leq z Z]
          field_simp [(up z Z).ne']
        have e : (Real.sqrt (f z*u₂ z)-Λ z*u₂ z)*(Real.sqrt (f z*u₂ z)+Λ z*u₂ z)=0 := by
          nlinarith only [a₂,b₂]
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (ne_of_gt
          (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos (lp z Z) (up z Z)))))
      have fEq : (Λ z)^2*u₂ z=f z := by rw [leq z Z,div_mul_cancel₀ _ (up z Z).ne']
      rw [L,←fEq]
      field_simp [rr.ne',(qp z Z).ne',(lp z Z).ne'] <;> ring
  refine ⟨R,R1,Rp,Rc,fun x hx=>⟨fp x hx,qp x hx,lp x hx⟩,
    fun i j=>⟨as i j,(out i j).1⟩,⟨cs,(out 0 0).2⟩,fun i=>⟨ts i,?_⟩⟩
  exact actualOuter_same_log_weight_can_pay_previous_pure_order _ 1
    (actualOuter_same_original_harmonic_orbit_shift_has_all_order_two_log_words D.critical D.cutDomain i)

#print axioms the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift
end
end
end EMClassification.Tod3.C30RSeatFlux
