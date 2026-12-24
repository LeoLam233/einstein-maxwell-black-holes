import C30RTod5TheSameRegularTimeCovectorInheritsStrictPhysicalTemporalityFromTheScaledActualRoomR2
import C30RTod5TheSamePhysicalClockObserverIsBoundedOnEveryRegularFiniteColumnAfterItsLiteralInverseClockScalingR4
import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom
import C30RTod5TheTrueCentralAffineTimeObserverConvertsItsActualAngleToBothNativeSlopeAndPressurePricesR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- An actual uniform comparison angle transports to bounded
regular first jets and strict regular pressure of the same graph.
The sign of the vector in a local written chart is fixed by its
actual timelike vertical. The normal line, observer, inverse-time
scale and true spatial legs are unchanged in this operation. -/
theorem c30rTod5_the_same_positive_finite_graph_keeps_its_measured_comparison_angle_and_controls_all_true_regular_columns_and_pressure
    (G B:Cov2)(h w:V→ℝ)(x q:V)(n:E)(I:E≃L[ℝ]E)
    (κ ρ t H m M A b:ℝ)(kp:0<κ)(rp:0<ρ)(mp:0<m)(Ap:0≤A)(bp:0<b)(tH:|t|≤H)(y:Ω)
    (ws:DifferentiableAt ℝ w q):
    let js:=actualGraphTiltedRepackImmersion h
    let jr:=actualGraphTiltedRepackImmersion w
    let z:=js x
    let p:=jr q
    let T:=c30rTod5ActualRegularFiniteTime κ
    let D:=(2*Real.exp (κ*H)/κ)/Real.sqrt m
    let C:=Real.sqrt (A+D^2)
    p=c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint ρ (κ*t) y) →
    IsUnit (G z).det→IsUnit (B p).det→(G z).transpose=G z→(B p).transpose=B p→
    (∃F:E≃L[ℝ]E,∀a c,chartB G z a c=graphMinkowskiPair (F a) (F c))→
    (∀a c,chartB G z a c=chartB B p (I a) (I c)) →
    (∀a,fderiv ℝ T p (I a)=ρ⁻¹*fderiv ℝ (axisRead 0) z a) →
    m≤graphActualClockSquare G (axisRead 0) z→chartB G z n n= -1→
    chartB G z (eAxis 0) (eAxis 0)<0→chartB G z n (eAxis 0)<0→
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤M→
    (∀a,chartB G z n (fderiv ℝ js x a)=0) →
    (∀a:V,∃c:V,I (fderiv ℝ js x c)=fderiv ℝ jr q a) →
    b^2≤ -B p 0 0→(∀i:Ix4,|B p i i|≤A)→
    (∀i:Ix3,|(actualGraphFullJetDisplay w q).2.2 i|≤ M*(C+D)/b) ∧
    ‖(actualGraphFullJetDisplay w q).2.2‖≤3*(M*(C+D)/b) ∧
    (2*M*D)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) p:=by
  intro js jr z p T D C pEq gD bD gSym bSym lor pair cl gPrice un tG fut angle ort legs bPrice vals
  have S(a c:E):chartB B p a c=chartB B p c a:=
    c30rLead14_written_symm_of_same_matrix B p a c
      (fun i j=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) bSym).symm)
  obtain ⟨F,frame⟩:=lor
  let J:=I.symm.trans F
  have bFrame(a c:E):chartB B p a c=graphMinkowskiPair (J a) (J c):=by
    change _=graphMinkowskiPair (F (I.symm a)) (F (I.symm c))
    rw [←frame,pair,I.apply_symm_apply,I.apply_symm_apply]
  have positive(a:E)(an:chartB B p a a<0)(c:E)(ac:chartB B p a c=0)(cn:c≠0):0<chartB B p c c:=by
    by_contra! bad
    have ne:J c≠0:=fun h=>cn (J.injective (h.trans J.map_zero.symm))
    have res:=c30rLead14_minkowski_causal_perp_written (J c) (J a) ne (bFrame c c ▸ bad)
      (bFrame c a ▸ (S c a).trans ac)
    rw [←bFrame] at res
    exact an.not_ge res
  let N:=I n
  let Z:=graphActualTemporalObserver B T p
  have P:=c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
    G B (axisRead 0) T z p I ρ⁻¹ (inv_pos.mpr rp) gD bD bSym (mp.trans_le gPrice) pair cl
  have qB:m≤ρ^2*graphActualClockSquare B T p:=by
    rw [P.2.1,←mul_assoc,show ρ^2*ρ⁻¹^2=1 by rw [←mul_pow,mul_inv_cancel₀ rp.ne',one_pow],one_mul]
    exact gPrice
  have zu:chartB B p Z Z= -1:=actualGraph_temporalObserver_unit B T p bD P.1
  have nu:chartB B p N N= -1:=(pair n n).symm.trans un
  have nt:chartB B p N N<0:=by rw [nu];norm_num
  have F0:0<fderiv ℝ (axisRead 0) z (eAxis 0):=by rw [(axisRead 0).fderiv];norm_num [axisRead,eAxis]
  have lo:=c30rTod5_the_true_regraph_normal_and_temporal_wall_observer_have_the_same_future_unit_angle_from_the_same_physical_time_leg
    G (axisRead 0) z n (eAxis 0) gD gSym (mp.trans_le gPrice) un tG fut F0 F frame
  have measure:-chartB B p N Z∈Icc 1 M:=by
    change 1≤ -chartB B p N Z ∧ -chartB B p N Z≤M
    rw [←P.2.2 n]
    exact ⟨lo,angle⟩
  have T0:chartB B p (eAxis 0) (eAxis 0)=B p 0 0:=by rw [chartB_eval];simp [eAxis]
  have tn:chartB B p (eAxis 0) (eAxis 0)<0:=by
    rw [T0]
    linarith only [bPrice,sq_pos_of_pos bp]
  have nz:chartB B p N (eAxis 0)≠0:=by
    intro v
    have k:(eAxis 0:E)≠0:=by
      intro e0
      simpa [e0] using tn
    exact (positive N nt (eAxis 0) v k).not_gt tn
  obtain ⟨c,cc,normalTime⟩:∃c:ℝ,c*c=1 ∧ chartB B p (c • N) (eAxis 0)<0:=by
    by_cases s:chartB B p N (eAxis 0)<0
    · exact ⟨1,by norm_num,by simpa only [one_smul] using s⟩
    · refine ⟨-1,by norm_num,?_⟩
      simpa only [neg_smul,one_smul,map_neg,ContinuousLinearMap.neg_apply,neg_lt_zero] using
        lt_of_le_of_ne (le_of_not_gt s) (Ne.symm nz)
  have cpair(a r:E):chartB B p (c • a) (c • r)=chartB B p a r:=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,←mul_assoc,cc,one_mul]
  have absC:|c|=1:=by
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,pow_two,cc,one_pow])
  have Dp:0<D:=div_pos (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) kp) (Real.sqrt_pos.mpr mp)
  have pay(i:Ix4):|chartB B p Z (eAxis i)|≤D:=by
    let p₀:=c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint ρ (κ*t) y)
    have eq:p=p₀:=pEq
    have bd:IsUnit (B p₀).det:=by rw [←eq];exact bD
    have bt:(B p₀).transpose=B p₀:=by rw [←eq];exact bSym
    have qb:m≤ρ^2*graphActualClockSquare B T p₀:=by rw [←eq];exact qB
    have out:=c30rTod5_the_same_real_finite_time_observer_has_uniform_pairings_on_all_four_regular_columns_from_the_actual_inverse_clock_scale
      B κ ρ t H m kp rp mp tH y bd bt qb i
    change |chartB B p (graphActualTemporalObserver B T p) (eAxis i)|≤D
    rw [eq]
    exact out
  have vpay(i:Ix4):|chartB B p (c • Z) (eAxis i)|≤D:=by
    simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,absC,one_mul] using pay i
  have cost(i:Ix3):
      let a:=actualAxisRepack.symm (0,endUnitAxis i)
      |chartB B p (c • Z) a|≤D ∧ chartB B p a a+(chartB B p (c • Z) a)^2≤C^2:=by
    intro a
    have ax:a=eAxis i.succ:=by
      apply actualAxisRepack.injective
      rw [show a=actualAxisRepack.symm (0,endUnitAxis i) from rfl,actualAxisRepack.apply_symm_apply]
      apply Prod.ext
      · change 0=eAxis i.succ 0;simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]
      · apply PiLp.ext;intro r;change endUnitAxis i r=eAxis i.succ r.succ;simp [endUnitAxis,eAxis,eq_comm]
    rw [ax]
    refine ⟨vpay i.succ,?_⟩
    have c2:C^2=A+D^2:=Real.sq_sqrt (add_nonneg Ap (sq_nonneg D))
    have a0:chartB B p (eAxis i.succ) (eAxis i.succ)≤A:=by
      rw [chartB_eval]
      simpa [eAxis] using (le_abs_self _).trans (vals i.succ)
    have b0:(chartB B p (c • Z) (eAxis i.succ))^2≤D^2:=
      sq_le_sq.mpr (by simpa only [abs_of_pos Dp] using vpay i.succ)
    linarith only [a0,b0,c2]
  have ort'(a:V):chartB B p (c • N) (fderiv ℝ jr q a)=0:=by
    obtain ⟨u,eq⟩:=legs a
    rw [←eq]
    change chartB B p (c • I n) (I (fderiv ℝ js x u))=0
    rw [←I.map_smul,←pair,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,ort,mul_zero]
  have orient:-chartB B p (c • Z) (c • N)∈Icc 1 M:=by rw [cpair,S Z N];exact measure
  have actual:=c30rTod5_the_same_regular_finite_half_graph_needs_only_its_own_measured_angle_to_pay_its_actual_first_jet_and_pressure
    B w q (c • N) (c • Z) M b D D C bp Dp Dp.le (Real.sqrt_nonneg _) ws bSym bD S positive
      ((cpair _ _).trans nu) ((cpair _ _).trans zu) orient (T0.symm ▸ bPrice) (vpay 0)
      normalTime cost ort'
  exact ⟨actual.1,actual.2.1,actual.2.2.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_finite_graph_keeps_its_measured_comparison_angle_and_controls_all_true_regular_columns_and_pressure
