import C30RTod5TheOriginalOpticalPrimitiveChamberPaysAllJetsOfItsRegularLorentzCorrectionOnItsTrueCompactRangeR2
import C30RTod5TheSamePhysicalPressureAndLorentzValueSurviveAnyActualPositiveAnnularAmplitudeR2
import integration_tod3.RestActualRemainderHessianLogStep
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "V" => SpaceModel
local notation "P" => C30RTod5ActualAnnularPrimitive

theorem c30rTod5_the_same_positive_annular_amplitude_returns_every_true_interior_jet_to_the_original_optical_correction
    (γ:SpatialCov2)(l s:V→ℝ)(θ p:V→Ix3→ℝ)(e:V→ℝ)(F:V→V→P)(R T κ:ℝ)
    (T1:1≤T)(TR:2*R≤T)(kp:0<κ)
    (old:∀z:V,R<‖z‖→(1/2:ℝ)≤γ z 0 0 ∧ (1/2:ℝ)≤(γ z).det ∧ 0<l z ∧ l z≤κ*‖z‖)
    (ep:∀x:V,T<‖x‖→0<e x)
    (far:∀A:ℝ,1≤A→∃T',∀x:V,T'<‖x‖→(e x)^2*A≤1/2)
    (field:∀x y:V,T<‖x‖→y∈ball (0:V) 2→
      let ρ:=‖x‖/4
      let z:=actualGraphOuterDilation x ρ y
      let c:=ρ/e x
      F x y=(((fun i j=>γ z i j),((ρ^2*(γ z 0 0/(l z)^2),s z),e x)),(c • θ z,c • p z)))
    (jets:∀j:ℕ,∃B≥0,∀x:V,T<‖x‖→
      ContDiffOn ℝ ∞ (F x) (ball (0:V) 2) ∧ ∀y∈ball (0:V) 2,∀n≤j,‖iteratedFDeriv ℝ n (F x) y‖≤B):
    let w:=c30rTod5LiteralPhysicalOpticalFactorCorrection γ l s θ p
    ∃ T'≥T,ContDiffOn ℝ ∞ w (restActualExteriorOpen T') ∧
      (∀x:V,T'<‖x‖→0<1-actualOuterNativePressureNormSquare (γ x) (l x) (s x) (θ x) (p x)) ∧
      ∀j:ℕ,∃C≥0,∀x:V,T'<‖x‖→
        ‖iteratedFDeriv ℝ j (fun y=>w (actualGraphOuterDilation x (‖x‖/4) y)) 0‖≤C*(e x)^2:=by
  intro w
  obtain ⟨B,B0,head⟩:=jets 0
  let d:=min (1/2:ℝ) (1/(128*κ^2))
  have dp:0<d:=lt_min (by norm_num) (by positivity)
  obtain ⟨A,A1,K,Kc,KO,inK⟩:=c30rTod5_the_same_optical_raw_packet_has_a_fixed_compact_normalization_chamber B d dp
  obtain ⟨T₀,sizes⟩:=far A A1
  let T':=max T T₀
  let I:={x:V//T'<‖x‖}
  let U:=ball (0:V) 2
  have TT:T≤T':=le_max_left _ _
  have TT1:1≤T':=T1.trans TT
  have t(i:I):T<‖i.val‖:=TT.trans_lt i.property
  let pD(i:I)(y:V):=actualGraphOuterDilation i.val (‖i.val‖/4) y
  let F'(i:I):V→P:=F i.val
  have oldRoom(i:I)(y:V)(hy:y∈U):R<‖pD i y‖:=by
    have r0:0<‖i.val‖:=zero_lt_one.trans (T1.trans_lt (t i))
    have h:‖i.val‖/2≤‖pD i y‖:=(rest_actual_outer_affine_annulus_comparability i.val y r0 hy).1
    have q:2*R<‖i.val‖:=TR.trans_lt (t i)
    linarith only [h,q]
  have room(i:I)(y:V)(hy:y∈U):F' i y∈c30rTod5OpticalFourRawCompactBox B d:=by
    have F0:‖F' i y‖≤B:=by
      simpa only [norm_iteratedFDeriv_zero] using (head i.val (t i)).2 y hy 0 le_rfl
    let z:=pD i y
    let ρ:=‖i.val‖/4
    have r0:0<‖i.val‖:=zero_lt_one.trans (T1.trans_lt (t i))
    have rp:0<ρ:=div_pos r0 (by norm_num)
    have h:=old z (oldRoom i y hy)
    have zBound:‖z‖≤2*‖i.val‖:=(rest_actual_outer_affine_annulus_comparability i.val y r0 hy).2
    have rad:l z≤8*κ*ρ:=h.2.2.2.trans ((mul_le_mul_of_nonneg_left zBound kp.le).trans_eq (by dsimp only [ρ];ring))
    have aL:=c30rTod5_the_retained_optical_orbit_slot_has_one_positive_floor_before_the_height_is_read
      _ _ _ _ h.1 h.2.2.1 rp kp rad
    have gram:c30rTod5AnnularPrimitiveGamma (F' i y)=γ z:=by
      change c30rTod5AnnularPrimitiveGamma (F i.val y)=_
      rw [field i.val y (t i) hy]
      rfl
    have g0:(F' i y).1.1 0 0=γ z 0 0:=by
      change (F i.val y).1.1 0 0=_
      rw [field i.val y (t i) hy]
    have a0:(F' i y).1.2.1.1=ρ^2*(γ z 0 0/(l z)^2):=by
      change (F i.val y).1.2.1.1=_
      rw [field i.val y (t i) hy]
    refine ⟨⟨⟨?_,(min_le_left _ _).trans (gram.symm ▸ h.2.1)⟩,
      (min_le_left _ _).trans (g0.symm ▸ h.1)⟩,(min_le_right _ _).trans (a0.symm ▸ aL)⟩
    rw [mem_closedBall,dist_zero_right]
    exact F0
  have amp(i:I)(y:V)(hy:y∈U):(F' i y).1.2.2=e i.val:=by
    change (F i.val y).1.2.2=e i.val
    rw [field i.val y (t i) hy]
  have fm(i:I):MapsTo (F' i) U K:=by
    intro y hy
    apply inK _ (room i y hy)
    rw [amp i y hy]
    exact sizes i.val ((le_max_right _ _).trans_lt i.property)
  have Qeq(i:I)(y:V)(hy:y∈U):c30rTod5ActualOpticalPrimitiveQ (F' i y)=
      actualOuterNativePressureNormSquare (γ (pD i y)) (l (pD i y)) (s (pD i y)) (θ (pD i y)) (p (pD i y)):=by
    let z:=pD i y
    have h:=old z (oldRoom i y hy)
    have hp:0<‖i.val‖/4:=div_pos (zero_lt_one.trans (T1.trans_lt (t i))) (by norm_num)
    change c30rTod5ActualOpticalPrimitiveQ (F i.val y)=_
    rw [field i.val y (t i) hy]
    exact c30rTod5_the_literal_annular_physical_pressure_is_the_same_at_every_true_positive_amplitude
      (γ z) (l z) (s z) (‖i.val‖/4) (e i.val) (θ z) (p z)
      ((by norm_num:(0:ℝ)<1/2).trans_le h.1) h.2.2.1 hp (ep i.val (t i))
  have pos(i:I)(y:V)(hy:y∈U):0<1-c30rTod5ActualOpticalPrimitiveQ (F' i y):=(KO (fm i hy)).2
  let G(i:I):V→ℝ:=c30rTod5RegularOpticalLorentzCorrection∘F' i
  have all(j:ℕ):(∀i,ContDiffOn ℝ ∞ (G i) U) ∧
      ∃C≥0,∀i y,y∈U→‖iteratedFDeriv ℝ j (G i) y‖≤C:=by
    obtain ⟨D,D0,J⟩:=jets j
    exact c30rTod5_all_finite_jets_of_the_same_true_regular_optical_correction_are_paid_on_its_one_compact_chamber
      F' U isOpen_ball K Kc KO (fun i=>(J i.val (t i)).1) fm j D D0
      (fun i y hy n hn=>(J i.val (t i)).2 y hy n hn)
  have literal(i:I):EqOn (w∘pD i) (fun y=>(e i.val)^2*G i y) U:=by
    intro y hy
    change (Real.sqrt (1-actualOuterNativePressureNormSquare (γ (pD i y)) (l (pD i y))
      (s (pD i y)) (θ (pD i y)) (p (pD i y))))⁻¹-1=_
    rw [←Qeq i y hy,←amp i y hy]
    exact c30rTod5_the_same_physical_Lorentz_factor_minus_one_is_the_exact_amplitude_square_times_its_smooth_correction
      (F' i y) (pos i y hy)
  have GS:∀i,ContDiffOn ℝ ∞ (G i) U:=(all 0).1
  have actualA(i:I):ContDiffOn ℝ ∞ (w∘pD i) U:=
    (contDiffOn_const.mul (GS i)).congr (literal i)
  have y0:(0:V)∈U:=mem_ball_self (by norm_num)
  refine ⟨T',TT,c30rTod5_the_actual_unscaled_optical_correction_has_its_true_affine_annular_smoothness_back_in_the_native_chart
    w T' TT1 (fun x hx=>actualA ⟨x,hx⟩),?_,?_⟩
  · intro x hx
    let i:I:=⟨x,hx⟩
    have z0:pD i 0=x:=by simp [pD,i,actualGraphOuterDilation]
    have h:=pos i 0 y0
    rw [Qeq i 0 y0,z0] at h
    exact h
  · intro j
    obtain ⟨C,C0,jet⟩:=(all j).2
    refine ⟨(3:ℝ)^j*C,by positivity,fun x hx=>?_⟩
    let i:I:=⟨x,hx⟩
    let L:=fun y=>(e x)^2*G i y+0-0*G i y
    have hEq:EqOn (w∘pD i) L U:=fun y hy=>by
      simpa only [L,add_zero,zero_mul,sub_zero] using literal i hy
    have words(J:List Ix3)(hj:J.length=j):|restTrueCartesianIterated J (w∘pD i) 0|≤C*(e x)^2:=by
      have E:=rest_actual_repeated_Cartesian_congr_open U isOpen_ball (w∘pD i) L hEq J y0
      have F:=c30rTod5_the_true_cartesian_derivatives_of_a_scaled_difference_keep_only_the_original_two_graph_jets
        U isOpen_ball (G i) (G i) (GS i) (GS i) ((e x)^2) 0 0 J y0
      rw [E,actualOuter_rest_original_cartesian_words_are_same_words,F]
      simp only [ite_self,add_zero,zero_mul,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg (e x))]
      have g:=c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet
        U isOpen_ball (G i) (GS i) 0 y0 J
      rw [hj] at g
      exact (mul_le_mul_of_nonneg_left (g.trans (jet i 0 y0)) (sq_nonneg _)).trans_eq (mul_comm _ _)
    change ‖iteratedFDeriv ℝ j (w∘pD i) 0‖≤(3:ℝ)^j*C*(e x)^2
    exact (actualOuter_native_iterated_jet_norm_from_original_cartesian_words U isOpen_ball
      (w∘pD i) (actualA i) j 0 y0 (C*(e x)^2) (mul_nonneg C0 (sq_nonneg _)) words).trans_eq (by ring)

#print axioms c30rTod5_the_same_positive_annular_amplitude_returns_every_true_interior_jet_to_the_original_optical_correction
end
end EMClassification.Tod4
