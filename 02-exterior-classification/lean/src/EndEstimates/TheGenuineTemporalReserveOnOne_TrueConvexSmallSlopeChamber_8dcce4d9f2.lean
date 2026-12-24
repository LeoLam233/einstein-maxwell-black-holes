import C30RTod6TheGenuineWrittenMetricAndItsSixteenOrdinaryJetsGiveAllOriginalNonstationaryCoefficientPricesOnEachCompactFullJetChamber
import C30RTod5TheActualBufferedPressureChambersOfTheSameExtremeMetricPayAllMeasuredFluxSourceAndUniformEllipticityInputsOfTheNativeIndexedEstimate
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
import C30RTod5TheGenuineAlreadySolvedExtremeOldRoofWithItsOwnOriginalMetricPricesHasAllThreeNativeFirstSlopesUniformlyVanishingOnOneRealInteriorBallR2
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet
private theorem thickPhysicalSlopeChamberMU
    {A C:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup C][NormedSpace ℝ C]
    [ProperSpace C](S U:Set (A×C))(compact:IsCompact S)(openU:IsOpen U)(su:S⊆U):
    ∃c>0,∃T:Set (A×C),IsCompact T ∧ T⊆U ∧
      ∀a p,(a,(0:C))∈S→‖p‖≤c→(a,p)∈T:=by
  classical
  choose r rp h using fun q:↥S=>Metric.isOpen_iff.mp openU q.val (su q.property)
  let Vp:=fun q:↥S=>ball q.val (r q/2)
  have cover:S⊆⋃q:↥S,Vp q:=by
    intro x xs
    exact mem_iUnion.mpr ⟨⟨x,xs⟩,mem_ball_self (half_pos (rp _))⟩
  obtain ⟨s,cov⟩:=compact.elim_finite_subcover Vp (fun _=>isOpen_ball) cover
  have finiteLower(s:Finset ↥S):∃d>0,∀q∈s,d≤r q/2:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | insert q s no ih=>
      obtain ⟨d,dp,all⟩:=ih
      refine ⟨min d (r q/2),lt_min dp (half_pos (rp _)),?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x;exact min_le_right _ _
      · exact (min_le_left _ _).trans (all x mem)
  obtain ⟨c,cp,cs⟩:=finiteLower s
  let shift:((A×C)×C)→A×C:=fun z=>(z.1.1,z.1.2+z.2)
  have shiftC:Continuous shift:=continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)
  let T:=shift '' (S×ˢclosedBall (0:C) c)
  refine ⟨c,cp,T,(compact.prod (isCompact_closedBall _ _)).image shiftC,?_,?_⟩
  · rintro _ ⟨⟨v,w⟩,⟨vs,ws⟩,rfl⟩
    obtain ⟨q,hq,close⟩:=mem_iUnion₂.mp (cov vs)
    have wbd:‖w‖≤c:=by simpa only [mem_closedBall,dist_zero_right] using ws
    have step:dist (shift (v,w)) v≤c:=by
      change max (dist v.1 v.1) (dist (v.2+w) v.2)≤_
      simp only [dist_self,dist_eq_norm,add_sub_cancel_left]
      exact max_le cp.le wbd
    apply h q
    apply lt_of_le_of_lt (dist_triangle _ v _)
    exact (add_lt_add_of_le_of_lt (step.trans (cs q hq)) (mem_ball.mp close)).trans_eq (add_halves _)
  · intro a p az ps
    have hit:((a,(0:C)),p)∈S×ˢclosedBall (0:C) c:=⟨az,by simpa only [mem_closedBall,dist_zero_right] using ps⟩
    exact ⟨_,hit,by change (a,(0:C)+p)=(a,p);rw [zero_add]⟩

/-- The same family of genuine metric matrices with a temporal material clock
has a common convex small-slope box. All full derivatives of the originally
time-dependent flux and source on that box and the ellipticity of each
actual positive-pressure symbol are paid by these matrices themselves. -/
theorem c30rTod6_the_actual_metric_family_with_one_material_clock_reserve_supplies_its_own_convex_small_slope_full_jet_box_and_its_true_uniform_elliptic_symbol
    {I:Type*}(G:I→Cov2)(W K:Set E)(Wo:IsOpen W)(Kc:IsCompact K)(Kv:Convex ℝ K)(KW:K⊆W)
    (A A₁ ν ℓ:ℝ)(Ap:0≤A)(A₁p:0≤A₁)(νp:0<ν)(ℓp:0<ℓ)
    (slots:∀e,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G e z i j) W)
    (two:∀e,∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,‖iteratedFDeriv ℝ n (fun w=>G e w i j) z‖≤A)
    (original:∀e z,z∈K→(G e z).det≤ -ν ∧ ‖(G e z)⁻¹‖≤A₁ ∧ ℓ≤graphActualClockSquare (G e) (axisRead 0) z ∧
      (G e z).transpose=G e z ∧ ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G e z) v w=graphMinkowskiPair (L v) (L w)):
    let O:=fun e=>c30rTod5OriginalPositivePhysicalFullJetRoom (G e) W
    ∃c>0,∃KJ:Set J,IsCompact KJ ∧ Convex ℝ KJ ∧
    (∀q:J,q∈KJ ↔ actualGraphNativeFullJetEvent q∈K ∧ ‖q.2.2‖≤c) ∧
    (∀e,IsOpen (O e) ∧ KJ⊆O e ∧ (∀i:Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux (G e) i) (O e)) ∧
             ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource (G e)) (O e)) ∧
    ((∀n:ℕ,∀i j:Ix4,∃b≥0,∀e z,z∈K→‖iteratedFDeriv ℝ n (fun w=>G e w i j) z‖≤b)→
      ∀k:ℕ,∃b≥0,∀e q,q∈KJ→(∀i:Ix4,‖iteratedFDeriv ℝ k (actualGraphVerticalFrozenJetFlux (G e) i) q‖≤b) ∧
        ‖iteratedFDeriv ℝ k (actualGraphVerticalOriginalLowerSource (G e)) q‖≤b) ∧
    ∀m>0,∃ell>0,∀e q,q∈KJ→m≤actualGraphNativeFullJetPressure (G e) q→
      let Aij:=fun i j:Ix3=>fderiv ℝ (actualGraphVerticalFrozenJetFlux (G e) i.succ) q (0,0,endUnitAxis j)
      (∀i j,Aij i j=Aij j i) ∧ ∀v:V,ell*‖v‖^2≤spinPhysicalQuadratic Aij (fun i=>v i):=by
  classical
  intro O
  let C:=A+A₁+A*‖eAxis 0‖
  have Cp:0≤C:=by dsimp [C];positivity
  have AC:A≤C:=by dsimp [C];nlinarith only [A₁p,mul_nonneg Ap (norm_nonneg (eAxis 0))]
  have A₁C:A₁≤C:=by dsimp [C];nlinarith only [Ap,mul_nonneg Ap (norm_nonneg (eAxis 0))]
  have AtC:A*‖eAxis 0‖≤C:=by dsimp [C];linarith only [Ap,A₁p]
  have mat(e:I):=c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
       (G e) W K Wo KW A Ap (slots e) (two e)
  obtain ⟨S,Sc,Sr,_,_,_,enter⟩:=c30rTod5_one_actual_determinant_inverse_and_conormal_price_puts_every_true_written_metric_and_slope_in_one_compact_regular_chamber C ν ℓ νp ℓp
  have roomOpen:IsOpen c30rTod5PhysicalSlopeCurrentRoom:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room.1
  have zero(e:I)(z:E)(hz:z∈K):(G e z,(0:V))∈S:=by
    have pz:c30rTod5OwnMatrixConormalPressure (G e z,(0:V))=graphActualClockSquare (G e) (axisRead 0) z:=by
      rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric]
      change c30rTod5SameInverseMatrixSlopeSquare (G e z)⁻¹ (0:V)=_
      simp [c30rTod5SameInverseMatrixSlopeSquare]
    exact enter _ _ (((mat e).2 z hz).1.trans AC) ((original e z hz).2.1.trans A₁C) (by simpa only [norm_zero] using Cp) (original e z hz).1 (pz.symm ▸ (original e z hz).2.2.1)
  obtain ⟨c,cp,T,Tc,Tr,put⟩:=thickPhysicalSlopeChamberMU S _ Sc roomOpen Sr
  let ev:=c30rTod5FullPhysicalEventCLM
  let sl:=c30rTod5FullPhysicalSlopeCLM
  let KJ:=ev ⁻¹' K ∩ sl ⁻¹' closedBall (0:V) c
  let back:E×V→J:=fun z=>((actualAxisRepack z.1).2,(actualAxisRepack z.1).1,z.2)
  have sb:Continuous back:=(actualAxisRepack.continuous.comp continuous_fst).snd.prodMk ((actualAxisRepack.continuous.comp continuous_fst).fst.prodMk continuous_snd)
  have KJe:KJ=back '' (K×ˢclosedBall (0:V) c):=by
    ext q
    constructor
    · intro h
      refine ⟨(ev q,sl q),h,?_⟩
      change ((actualAxisRepack (actualAxisRepack.symm (q.2.1,q.1))).2,(actualAxisRepack (actualAxisRepack.symm (q.2.1,q.1))).1,q.2.2)=q
      simp
    · rintro ⟨⟨z,p⟩,h,rfl⟩
      change actualAxisRepack.symm ((actualAxisRepack z).1,(actualAxisRepack z).2)∈K ∧ p∈closedBall 0 c
      change z∈K ∧ p∈closedBall (0:V) c at h
      simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using h
  have kc:IsCompact KJ:=KJe ▸ ((Kc.prod (isCompact_closedBall _ _)).image sb)
  have cv:Convex ℝ KJ:=(Kv.linear_preimage ev.toLinearMap).inter ((convex_closedBall (0:V) c).linear_preimage sl.toLinearMap)
  have mem(q:J):q∈KJ ↔ actualGraphNativeFullJetEvent q∈K ∧ ‖q.2.2‖≤c:=by
    change (actualGraphNativeFullJetEvent q∈K ∧ q.2.2∈closedBall 0 c) ↔ _
    simp only [mem_closedBall,dist_zero_right]
  have state(e:I)(q:J)(hq:q∈KJ):(G e (ev q),sl q)∈T:=put _ _ (zero e _ ((mem q).mp hq).1) ((mem q).mp hq).2
  have oo(e:I):IsOpen (O e) ∧ (∀i:Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux (G e) i) (O e)) ∧
           ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource (G e)) (O e):=
    c30rTod5_the_actual_extreme_nonstationary_metric_pays_its_real_open_positive_jet_room_and_both_original_equation_fields_are_smooth_there (G e) W Wo (mat e).1
  have ko(e:I):KJ⊆O e:=fun q hq=>⟨KW ((mem q).mp hq).1,Tr (state e q hq)⟩
  refine ⟨c,cp,KJ,kc,cv,mem,fun e=>⟨(oo e).1,ko e,(oo e).2⟩,?_,?_⟩
  · intro jets
    let TT:=closedBall (0:Mat) C
    have inside(e:I):MapsTo (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) KJ (T×ˢTT):=by
      intro q hq
      refine ⟨state e q hq,?_⟩
      rw [show TT=closedBall (0:Mat) C from rfl,mem_closedBall,dist_zero_right]
      exact (((mat e).2 _ ((mem q).mp hq).1).2.2.1).trans AtC
    let U₀:=ev ⁻¹' W
    have vo:IsOpen U₀:=Wo.preimage ev.continuous
    exact c30rTod6_the_sixteen_actual_written_metric_entries_pay_the_full_nonlinear_four_current_and_source_in_every_finite_jet_on_their_own_material_pressure_chamber G W Wo T TT Tc (isCompact_closedBall _ _) Tr (fun e=>(mat e).1)
        U₀ vo (fun _ h=>h) KJ kc (fun q hq=>KW ((mem q).mp hq).1) (fun _=>KJ) O (fun e=>(oo e).1) ko (fun _ _ h=>h.1) (fun _ _ h=>h)
        (fun _ _ h=>h.2) inside (fun n i j=>by obtain ⟨b,bp,h⟩:=jets n i j;exact ⟨b,bp,fun e q hq=>h e _ ((mem q).mp hq).1⟩)
  · intro m mp
    obtain ⟨_,_,ell,ellp,price⟩:=c30rTod5_the_real_extreme_metric_family_supplies_all_of_its_own_actual_uniform_indexed_coefficient_prices_on_its_true_buffered_chambers
      univ G W K Wo KW C c ν m Cp νp mp (fun e _=>(mat e).1)
      (fun e _ z zk=>by
        obtain ⟨a,b,t,h⟩:=(mat e).2 z zk
        exact ⟨a.trans AC,(original e z zk).2.1.trans A₁C,(original e z zk).1,b.trans AC,t.trans AtC,h.trans AtC⟩)
      (fun e _ z zk=>(original e z zk).2.2.2)
    refine ⟨ell,ellp,?_⟩
    intro e q hq p Aij
    have zK:=((mem q).mp hq).1
    have rc:=(price e (mem_univ e)).2.2 q ⟨zK,((mem q).mp hq).2,p⟩
    obtain ⟨L,iso⟩:=(original e _ zK).2.2.2.2
    have fd(i:Ix3):DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G e) i.succ) q:=(rc.1 i.succ).1
    refine ⟨(actualGraph_true_tilted_jet_slope_symbol_is_positive_from_the_same_lorentz_frame_and_pressure (G e) q.1 q.2.1 q.2.2 fd ((original e _ zK).1.trans_lt (neg_lt_zero.mpr νp)) (original e _ zK).2.2.2.1 (mp.trans_le p) L iso).1,?_⟩
    intro vv
    exact (rc.2.2.2 vv).trans_eq (by dsimp only [Aij]; unfold spinPhysicalQuadratic; simp only [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_metric_family_with_one_material_clock_reserve_supplies_its_own_convex_small_slope_full_jet_box_and_its_true_uniform_elliptic_symbol

