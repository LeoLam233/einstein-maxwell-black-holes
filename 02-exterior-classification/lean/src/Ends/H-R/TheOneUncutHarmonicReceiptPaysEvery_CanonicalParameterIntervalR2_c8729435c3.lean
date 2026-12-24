import C30RSeatEndsTheOriginalUncutHarmonicFieldsGenerateTheSmoothPhysicalSharpSlotsAndTheirExactFlatValuesOnOneCommonPositiveChamberOfTheErnstParameterR3
import C30RSeatEndsEverySmoothCoefficientOnTheOriginalUnitHarmonicStateKeepsItsInverseRadiusGainAtAllOrdersUniformlyThroughoutTheTruePositiveParameterIntervalR2

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
variable {M V:Type*}[TopologicalSpace M][TopologicalSpace V][ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel V]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ V]

private theorem fast_flat_row (g:SpaceModel→ℝ)(S:ℝ)(cs:ContDiffOn ℝ ∞ g (restActualExteriorOpen S))
    (ws:actualOuterAllCartesianWeightedRates g 2 actualOuterLogWeight)(N:ℕ):
    ∃t≥S,1≤t ∧ ∃A≥0,∀x:SpaceModel,t<‖x‖→∀k≤N,
      ‖iteratedFDeriv ℝ k g x‖≤A*actualOuterLogWeight x/‖x‖^(k+2):=by
  let v:=fun x:SpaceModel=>fun _:Unit=>g x
  let L:(Unit→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj ()
  have vc:ContDiffOn ℝ ∞ v (restActualExteriorOpen S):=contDiffOn_pi.mpr fun _=>cs
  have c0(x:SpaceModel)(hx:1≤‖x‖):0≤actualOuterLogWeight x:=add_nonneg zero_le_one (Real.log_nonneg hx)
  obtain ⟨t,ts,t1,A,A1,H⟩:=one_price_for_all_original_end_parameters_and_all_finitely_many_true_spatial_derivatives_of_the_same_written_slots
    (fun _:Unit=>v) S 0 2 actualOuterLogWeight c0 (fun _=>vc) (fun _ w _=>by
      obtain ⟨T,Tp,B,Bp,rr⟩:=ws w;exact ⟨T,Tp,B,Bp,fun _=>rr⟩) N
  have Ap:0≤A:=zero_le_one.trans A1
  refine ⟨t,ts,t1,‖L‖*A,mul_nonneg (norm_nonneg _) Ap,?_⟩
  intro x hx k hk
  have xd:x∈restActualExteriorOpen S:=ts.trans_lt hx
  have cp:=vc.contDiffAt ((rest_actual_exterior_isOpen S).mem_nhds xd)
  calc
    ‖iteratedFDeriv ℝ k g x‖=‖iteratedFDeriv ℝ k (L∘v) x‖:=rfl
    _≤‖L‖*‖iteratedFDeriv ℝ k v x‖:=L.norm_iteratedFDeriv_comp_left cp (by simp)
    _≤‖L‖*(A*actualOuterLogWeight x/‖x‖^(k+2)):=mul_le_mul_of_nonneg_left (H () x hx k (Nat.zero_le _) hk) (norm_nonneg _)
    _=_:=by ring

/-- One *physical* receipt supplies all three kinds of sharp slots. At flat
data the time and spatial slots are normalized, whereas the coefficient
of the mixed row itself need not be one. Its product keeps the faster
logarithmic weight of the true off-diagonal raw metric. -/
theorem the_same_actual_harmonic_field_has_uniform_sharp_regular_and_mixed_derivative_prices_to_every_order_without_assuming_a_tail_for_the_transformed_fields
    (H:ClassificationInput (M:=M) (S:=V))(τ:ℝ)(D:RestActualOriginalPhysicalEndReceipt H τ)
    (δ:ℝ)(δp:0<δ):
    let f:=physicalHarmonicEndFieldBook H τ D
    let S:=max D.productRadius D.cutRadius
    (∀ij:Option (Ix3×Ix3),∀N:ℕ,∃R≥max S 1,∃A≥0,∀s∈Icc δ 1,
      let field:=fun x=>originalHarmonicRegularAFEntry ij (s,f x)
      ContDiffOn ℝ ∞ field (restActualExteriorOpen R) ∧
      ∀x:SpaceModel,R<‖x‖→(s,f x)∈originalHarmonicSharpRoom ∧
        ‖field x-originalHarmonicRegularAFEntry ij (s,0)‖≤A/‖x‖ ∧
        (0<N→‖iteratedFDeriv ℝ N field x‖≤A/‖x‖^(N+1))) ∧
    ∀i:Ix3,∀N:ℕ,∃R≥max S 1,∃K≥0,∀s∈Icc δ 1,
      let field:=fun x=>originalHarmonicFastMixedAFFactor (s,f x)*originalPhysicalAFBookMetric (f x) i.succ 0
      ContDiffOn ℝ ∞ field (restActualExteriorOpen R) ∧
        ∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ N field x‖≤K*actualOuterLogWeight x/‖x‖^(N+2):=by
  intro f S
  obtain ⟨c,words,fast,_,_⟩:=the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ D
  obtain ⟨oo,base,rg,fg,_,_⟩:=the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization
  have bas(s:ℝ)(hs:s∈Icc δ 1):(s,(0:AFOriginalFields))∈originalHarmonicSharpRoom:=base s (δp.trans_le hs.1)
  constructor
  · intro ij N
    obtain ⟨R,R1,A,Ap,prices⟩:=one_original_finite_harmonic_state_gives_the_zeroth_and_all_differentiated_inverse_radius_gains_of_every_smooth_Ernst_coefficient_uniformly_in_its_true_parameter
      f S c words δ _ oo bas _ (rg ij) N
    refine ⟨R,R1,A,Ap,?_⟩
    intro s hs field
    obtain ⟨cs,pr⟩:=prices s hs
    exact ⟨cs,fun x hx=>⟨(pr x hx).1,(pr x hx).2.2⟩⟩
  · intro i N
    classical
    let g:=fun x=>originalPhysicalAFBookMetric (f x) i.succ 0
    have gs:ContDiffOn ℝ ∞ g (restActualExteriorOpen S):=contDiffOn_const.add
      ((show AFOriginalFields→L[ℝ]ℝ from ContinuousLinearMap.proj (some (Sum.inl (i.succ,0)))).contDiff.comp_contDiffOn c)
    obtain ⟨t,ts,t1,B,Bp,gr⟩:=fast_flat_row g S gs (fast i) N
    have prices(j:Fin (N+1)):=one_original_finite_harmonic_state_gives_the_zeroth_and_all_differentiated_inverse_radius_gains_of_every_smooth_Ernst_coefficient_uniformly_in_its_true_parameter
      f S c words δ _ oo bas _ fg j.val
    choose T T1 A Ap all using prices
    let R:=t+∑j,T j
    let C:=∑j,A j
    have T0(j):0≤T j:=zero_le_one.trans ((le_max_right _ _).trans (T1 j))
    have tr:t≤R:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>T0 j)
    have jr(j):T j≤R:=(Finset.single_le_sum (fun k _=>T0 k) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (zero_le_one.trans t1))
    have ac(j):A j≤C:=Finset.single_le_sum (fun k _=>Ap k) (Finset.mem_univ j)
    have C0:0≤C:=Finset.sum_nonneg fun k _=>Ap k
    let A0:ℝ:=(∑ j∈Finset.range (N+1),(N.choose j:ℝ))*(C*B)
    have Cb:0≤A0:=by dsimp only [A0];positivity
    refine ⟨R,(max_le ts t1).trans tr,A0,Cb,?_⟩
    intro s hs field
    let p:=fun x=>originalHarmonicFastMixedAFFactor (s,f x)
    let e0:Fin (N+1):=⟨0,Nat.succ_pos _⟩
    have ps:ContDiffOn ℝ ∞ p (restActualExteriorOpen R):=(all e0 s hs).1.mono (fun x hx=>(jr _).trans_lt hx)
    have gs':ContDiffOn ℝ ∞ g (restActualExteriorOpen R):=gs.mono (fun x hx=>(ts.trans tr).trans_lt hx)
    refine ⟨ps.mul gs',?_⟩
    intro x hx
    have un:1≤‖x‖:=t1.trans (tr.trans hx.le)
    have pos:0<‖x‖:=zero_lt_one.trans_le un
    have P(j:ℕ)(hj:j≤N):‖iteratedFDeriv ℝ j p x‖≤C*1/‖x‖^(j+0):=by
      let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
      have q:=(all k s hs).2 x ((jr k).trans_lt hx)
      cases j with
      | zero=>simpa [k,Real.norm_eq_abs] using q.2.1.trans (ac k)
      | succ j=>
        have hh:=q.2.2.2 (Nat.zero_lt_succ j)
        have den:‖x‖^(j+1)≤‖x‖^((j+1)+1):=by rw [pow_succ _ (j+1)];exact le_mul_of_one_le_right (pow_nonneg pos.le _) un
        simpa only [Nat.add_zero,mul_one] using hh.trans
          ((div_le_div_of_nonneg_right (ac k) (pow_nonneg pos.le _)).trans (div_le_div_of_nonneg_left C0 (pow_pos pos _) den))
    have fin:=the_uniform_physical_AF_product_rule_preserves_the_true_weight_of_both_factors_on_their_actual_open_room
      (restActualExteriorOpen R) (rest_actual_exterior_isOpen R) x hx p g ps gs' N 0 2 ‖x‖ C B 1 (actualOuterLogWeight x) pos P
      (fun j hj=>gr x (tr.trans_lt hx) j hj)
    simpa only [A0,one_mul,Nat.zero_add] using fin

#print axioms the_same_actual_harmonic_field_has_uniform_sharp_regular_and_mixed_derivative_prices_to_every_order_without_assuming_a_tail_for_the_transformed_fields
end
end EMClassification.C30RSeatEnds
