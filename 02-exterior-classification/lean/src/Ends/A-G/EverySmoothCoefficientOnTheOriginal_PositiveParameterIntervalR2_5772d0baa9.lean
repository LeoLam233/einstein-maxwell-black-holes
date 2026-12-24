import C30RSeatEndsTheUncutRestFieldAndAnArbitraryFrozenErnstParameterPayTheirActualJointFrechetJetBoundsWithoutChargingItsConstantZeroModeR2
import C30RSeatEndsExactUniformDifferentiatedAFPricesForACompactParameterAndOneFasterMixedEntryInThePhysicalCanonicalErnstEnd
import C30RSeat03SharpSmooth

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem one_original_finite_harmonic_state_gives_the_zeroth_and_all_differentiated_inverse_radius_gains_of_every_smooth_Ernst_coefficient_uniformly_in_its_true_parameter
    {I F:Type*}[Fintype I][NormedAddCommGroup F][NormedSpace ℝ F]
    (f:SpaceModel→I→ℝ) (S:ℝ) (c:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (word:∀i,actualOuterAllCartesianWeightedRates (fun x=>f x i) 1 actualOuterPureWeight)
    (δ:ℝ) (O:Set (ℝ×(I→ℝ))) (oo:IsOpen O) (base:∀s∈Icc δ 1,(s,(0:I→ℝ))∈O)
    (G:ℝ×(I→ℝ)→F) (cg:ContDiffOn ℝ ∞ G O) (N:ℕ) :
    ∃R≥max S 1,∃A≥0,∀s∈Icc δ 1,
      ContDiffOn ℝ ∞ (fun x=>G (s,f x)) (restActualExteriorOpen R) ∧
      ∀x:SpaceModel,R<‖x‖→(s,f x)∈O ∧ ‖G (s,f x)‖≤A ∧
        ‖G (s,f x)-G (s,0)‖≤A/‖x‖ ∧
        (0<N→‖iteratedFDeriv ℝ N (fun y=>G (s,f y)) x‖≤A/‖x‖^(N+1)) :=by
  classical
  let V:=Option I→ℝ
  let read:V→ℝ×(I→ℝ):=fun u=>(u none,fun i=>u (some i))
  let pack:ℝ×(I→ℝ)→V :=fun u=>actualAFParameterBook u.1 u.2
  have rb(s:ℝ)(h:I→ℝ):read (actualAFParameterBook s h)=(s,h):=rfl
  have rc:ContDiff ℝ ∞ read :=by
    apply ContDiff.prodMk
    · exact (ContinuousLinearMap.proj none:V→L[ℝ]ℝ).contDiff
    · exact contDiff_pi.mpr fun i=>(ContinuousLinearMap.proj (some i):V→L[ℝ]ℝ).contDiff
  have enc:Continuous pack:=by
    apply continuous_pi
    intro j
    cases j with
    | none=>exact continuous_fst
    | some i=>exact (continuous_apply i).comp continuous_snd
  obtain ⟨η,ep,B,b0,price⟩:=c30r_compact_sharp_parameter_flat_perturbation δ O oo base G (cg.of_le (by simp))
  let K:=pack '' (Icc δ 1 ×ˢ closedBall (0:I→ℝ) η)
  have kc:IsCompact K:=(isCompact_Icc.prod (isCompact_closedBall _ _)).image enc
  let Q:=read ⁻¹' O
  have qo:IsOpen Q:=oo.preimage rc.continuous
  have ko:K⊆Q:=by
    rintro _ ⟨⟨s,h⟩,⟨hs,hh⟩,rfl⟩
    exact (price s hs h (mem_closedBall_zero_iff.mp hh)).1
  have gg:ContDiffOn ℝ ∞ (G∘read) Q:=cg.comp rc.contDiffOn (fun _ h=>h)
  obtain ⟨ps,r,rs,r1,H,h1,hprice⟩:=
    the_same_true_AF_state_reaches_zero_with_one_inverse_radius_while_its_frozen_parameter_and_all_positive_spatial_jets_have_their_own_uniform_prices f S c word N
  let R:=max r (H/η)
  have far:max S 1≤R:=(max_le rs r1).trans (le_max_left _ _)
  have small(x:SpaceModel)(hx:R<‖x‖):‖f x‖≤η:=by
    have xp:0<‖x‖:=zero_lt_one.trans_le ((le_max_right _ _).trans (far.trans hx.le))
    exact (hprice x ((le_max_left _ _).trans_lt hx)).1.trans
      ((div_le_iff₀ xp).mpr (by simpa only [mul_comm] using (div_le_iff₀ ep).mp ((le_max_right _ _).trans hx.le)))
  have pin(s:ℝ)(hs:s∈Icc δ 1)(x:SpaceModel)(hx:R<‖x‖):actualAFParameterBook s (f x)∈K:=
    ⟨(s,f x),⟨hs,mem_closedBall_zero_iff.mpr (small x hx)⟩,rfl⟩
  have po(s:ℝ)(hs:s∈Icc δ 1): MapsTo (fun y=>actualAFParameterBook s (f y)) (restActualExteriorOpen R) Q :=
    fun x hx=>ko (pin s hs x hx)
  have sm(s:ℝ):ContDiffOn ℝ ∞ (fun x=>actualAFParameterBook s (f x)) (restActualExteriorOpen R):=
    (ps s).mono (fun x hx=>(show S<‖x‖ from (le_max_left S 1).trans_lt (far.trans_lt (show R<‖x‖ from hx))))
  have smooth(s:ℝ)(hs:s∈Icc δ 1):ContDiffOn ℝ ∞ (fun x=>G (s,f x)) (restActualExteriorOpen R):=
    gg.comp (sm s) (po s hs)
  have jets: ∃J≥0,∀s∈Icc δ 1,∀x:SpaceModel,R<‖x‖→0<N→
      ‖iteratedFDeriv ℝ N (fun y=>G (s,f y)) x‖≤J/‖x‖^(N+1) :=by
    by_cases n:0<N
    · obtain ⟨L,l0,bound⟩:=every_nonempty_derivative_of_a_smooth_compact_AF_coefficient_keeps_the_extra_inverse_radius_uniformly_in_its_frozen_parameter
        (E:=SpaceModel) (G∘read) Q K qo kc ko gg N n
      refine ⟨L*H^N,mul_nonneg l0.le (pow_nonneg (zero_le_one.trans h1) _),?_⟩
      intro s hs x hx _
      exact bound (fun y=>actualAFParameterBook s (f y)) (restActualExteriorOpen R) x ‖x‖ H
        (rest_actual_exterior_isOpen R) hx (pin s hs x hx) (po s hs) (sm s) (r1.trans ((le_max_left _ _).trans hx.le))
        (zero_le_one.trans h1) ((hprice x ((le_max_left _ _).trans_lt hx)).2 s)
    · exact ⟨0,le_rfl,fun _ _ _ _ h=>(n h).elim⟩
  obtain ⟨J,j0,jets⟩:=jets
  let A:=max B (max (B*H) J)
  refine ⟨R,far,A,b0.trans (le_max_left _ _),?_⟩
  intro s hs
  refine ⟨smooth s hs,?_⟩
  intro x hx
  obtain ⟨o,v,p⟩:=price s hs (f x) (small x hx)
  refine ⟨o,v.trans (le_max_left _ _),?_,fun n=>(jets s hs x hx n).trans (div_le_div_of_nonneg_right
    ((le_max_right (B*H) J).trans (le_max_right _ _)) (pow_nonneg (norm_nonneg _) _))⟩
  calc
    _ ≤ B*(H/‖x‖) := p.trans (mul_le_mul_of_nonneg_left (hprice x ((le_max_left _ _).trans_lt hx)).1 b0)
    _ = (B*H)/‖x‖ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)

#print axioms one_original_finite_harmonic_state_gives_the_zeroth_and_all_differentiated_inverse_radius_gains_of_every_smooth_Ernst_coefficient_uniformly_in_its_true_parameter
end
end EMClassification.C30RSeatEnds
