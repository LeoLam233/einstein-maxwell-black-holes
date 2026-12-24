import C30RTod6OneOriginalFixedPositiveRimControlsTheEntireTrueJoinedSolvedEndFromTheActualTwoPageHeightWithoutCrossSheetTimelikeTravel
import C30RTod5TheSameActualCurrentPureCapSuppliesBothOfItsTrueSignedCurvaturesInEveryOriginalCompactSolverChart

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
variable {J:I→Type*}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Apply the actual signed-domain maximum principle to the very same native parameter that was solved. -/
private theorem tod5ExtremeActualSignedRimComparison
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T Ω)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L I)
    (band:Set ℝ)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)(s:ℝ)(sBand:s∈band)
    (old:Bool×Q)(terminal:T)(i:I)(b:ℝ)(early:B.start i≤b)(bc:b<c i)
    (ℓ:ℝ)(lp:0<ℓ)(read:∀s,φ i s=ℓ*(Real.exp (-s)-Real.exp (-c i)))
    (h:ℝ→ℝ)(R₀ B₀:ℝ)(Rr:Real.exp (-b)<R₀)
    (hs:ContDiffOn ℝ ∞ h (Ioo (-R₀) R₀))
    (even:∀r∈Ioo (-R₀) R₀,h (-r)=h r)
    (endVal:h (Real.exp (-b)-Real.exp (-c i))=B₀)
    (bound:ℝ→ℝ)(hBound:∀r∈Icc (Real.exp (-c i)) (Real.exp (-b)),h (r-Real.exp (-c i))≤bound r):
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let q:D→Q:=fun x=>x.val.2.val
    let D₀:Set D:={x|q x∈(e i).source ∧ b≤(e i (q x)).1}
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base s u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H T),
    (∀x,A'.chart x=C.chart (j x))→(∀x z,F.G s x z=Z.actualTensor s (j x) z)→
    (∀x∈D₀,(e i (q x)).1=b→|u x|≤B₀)→
    (∀x∈interior D₀,c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter W s old terminal (e i) h (Real.exp (-c i)) x (j x))→
    ∀x∈D₀,|u x|≤h (Real.exp (-((e i) (q x)).1)-Real.exp (-c i)) ∧
      |u x|≤bound (Real.exp (-((e i) (q x)).1)) := by
  intro K d D C Z q D₀ A' F base u solved inv j charts same rim signs
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  obtain ⟨_,sm,price⟩:=F.the_same_normalized_sharp_zero_pays_every_native_room_input base s u inv solved
  have native(p:D):ContDiffOn ℝ 2 ((u:D→ℝ)∘(A'.chart p).symm) (A'.chart p).target:=(sm p).of_le (by simp)
  let f:=F.nativeSharp s
  have gEq(p:D):f.metricAt 0 p=fun z=>Z.actualTensor s (j p) (actualAxisRepack z).2:=by
    funext z
    let y:=(actualAxisRepack z).2
    have e:f.metricAt 0 p z=f.metricAt 0 p (actualFillingNativeADMRead p y):=by
      unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (e.trans (F.nativeSharpReadsAllOriginalMetricSlots s 0 p y)).trans (same p y)
  let U:D→ℝ:=fun x=>h (Real.exp (-((e i) (q x)).1)-Real.exp (-c i))
  have data(x:D)(hx:x∈interior D₀):=
    signs x hx
  refine c30rTod5_the_real_original_solved_graph_is_trapped_on_its_whole_actual_joined_end_by_the_one_chosen_even_power_profile
    B e er de sep c φ X i b early bc ℓ lp read h R₀ B₀ Rr hs even endVal bound hBound
    A' f 0 u u.continuous.continuousOn native (price 0).1 (price 0).2 rim ?_
  intro x hx
  let y:=A'.chart x x
  have xS:x∈(A'.chart x).source:=A'.memSource x
  have xs:x∈(C.chart (j x)).source:=charts x ▸ xS
  have Lr:∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀v w,actualFillingPair4 (f.metricAt 0 x (actualFillingNativeADMRead x y)) v w=graphMinkowskiPair (J v) (J w):=by
    rw [F.nativeSharpReadsAllOriginalMetricSlots,same]
    have yy:y=C.chart (j x) x:=congrArg (fun z:OpenPartialHomeomorph D SpaceModel=>z x) (charts x)
    rw [yy]
    exact (Z.physical_sign_and_frame sBand (i:=j x) ((C.chart (j x)).map_source xs)).2.2
  refine ⟨x,xS,?_,Lr,?_,?_,?_,?_⟩
  all_goals
    have v:=data x hx
    unfold c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter at v
    dsimp only at v ⊢
    simp only [gEq,charts,actualFillingNativeADMRead,c30rHeightSlope] at v ⊢
    first
      | exact v.1
      | exact v.2.2.1
      | exact v.2.1
      | exact v.2.2.2.2
      | exact v.2.2.2.1

set_option maxHeartbeats 0 in
/-- A genuine extreme cap and its nonpure physical power signs bound every actual solved height from one fixed original sphere on the two real pages. -/
theorem c30rTod5_one_fixed_original_extreme_reference_sphere_controls_the_same_solved_height_by_its_true_inverse_square_root_power_on_both_filled_pages_at_each_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (d₀ start:ℝ)(dp:0<d₀)
    (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
    ∃ b:ℝ, max start (B.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (θ:∀k,J k→OpenPartialHomeomorph (Y k) Ω)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,J k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.degenerate→
    P.timeUnits i=1→P.scale i=4*Real.exp (-c i)→
    (∀(a:J i),let j:Σk,J k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>P.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>P.γ j (ss,θ))
      let Y':=fun θ:Ω=>P.Y j (ss,θ)
      let V:=fun θ:Ω=>P.W j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ V z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (V z)=0 ∧ fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • V y) z=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,J k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    (∀x∈interior D₀,R.lo i≤d x.val.2→
      ∃(k:C30RTod5SignedFillIndex H (Σk,J k))(G:Cov2)(f:SpaceTimeModel→SpaceTimeModel)
        (z:SpaceTimeModel)(ε σ t cmin:ℝ),
        0<ε ∧ 0<cmin ∧ 0<z 1 ∧ (σ=1 ∨ σ= -1) ∧ x∈(C.chart k).source ∧
        f z=actualAxisRepack.symm (0,C.chart k x) ∧ IsUnit (actualChartJacobian f z).det ∧
        (∃V:Set SpaceTimeModel,IsOpen V ∧ z∈V ∧ ContDiffOn ℝ ∞ f V) ∧
        ε*z 1∈Icc ((4*Real.exp (-c i))/2) r₀ ∧
        (G=ᶠ[𝓝 z]fun w=>((actualChartJacobian f w).transpose*Z.actualTensor ss k (actualAxisRepack (f w)).2*actualChartJacobian f w)) ∧
        (∀ᶠ w in 𝓝 z,(ε*σ)*(f w) 0=w 0+t ∧
          Real.exp (-(e i ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=ε*w 1) ∧
        ActualMaterialPowerSignsAt G ε 1 (1/2) cmin true z)→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,J k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+17*(Real.exp (-(e i x.val.2.val).1))^(-(1/2:ℝ)):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,profiles⟩:=
    c30rTod5_one_fixed_original_reference_sphere_in_the_same_log_end_pays_both_rounded_power_profiles_for_all_later_cuts
      (e i) (max start (B.start i)) 0 d₀ le_rfl dp (fun r h=>tail r ((le_max_left _ _).trans_lt h))
  refine ⟨b,early,small,?_⟩
  intro r₀ rim
  refine ⟨rimC,rimRead,?_⟩
  intro c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock scale angular
    old terminal K d D C Z D₀ tst pre germs A' F base u solved inv j chart read B₀ rimBound
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  let ε:=4*Real.exp (-c i)
  let ρ:=Real.exp (-c i)
  have rpos:0<r₀:=Real.exp_pos _
  have eps:0<ε:=mul_pos (by norm_num) (Real.exp_pos _)
  have et:ε<r₀:=by
    change 4*Real.exp (-c i)<Real.exp (-b)
    rw [show (4:ℝ)*Real.exp (-c i)=Real.exp (Real.log 4-c i) by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]]
    exact Real.exp_lt_exp.mpr (by linarith only [late])
  obtain ⟨pay,h,hC,even,form,hB,rangeW,profile⟩:=profiles (c i) B₀ late
  let S:=fun r=>c30rTod5PhysicalSignedEndRadius ε r
  have rad:∀r∈Ioo (-(2*r₀)) (2*r₀),0<S r ∧
      0<1-(S r)^4*(deriv h r)^2 ∧
      (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=pay r ∧ deriv pay r<0:=by
    intro r hr
    have pr:=profile r hr
    simp only [if_true] at pr
    exact ⟨pr.1,pr.2.1.1,pr.2.1.2,pr.2.2⟩
  have pattern:EqOn h (fun r:ℝ=>if (0:ℝ)=0 then
        B₀+((ε/4+r)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ)))
        else B₀+(r₀^(1/2:ℝ)-(ε/4+r)^(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀)):=by
    intro r hr
    simpa only [if_true] using form hr
  have posForm:=c30rTod5_the_exact_rounded_reference_height_has_one_common_unrounded_power_and_its_local_smooth_germ_at_every_actual_switch_or_retained_radius
    0 ε ρ r₀ B₀ eps et rfl h (by simpa only [neg_mul] using hC) pattern
  have fixedForm:EqOn h (fun v:ℝ=>(B₀-r₀^(-(1/2:ℝ)))+1*(ρ+v)^(-(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀)):=by
    simpa only [if_true] using posForm.1
  have br:Real.exp (-(bcut i))<2*r₀:=
    (Real.exp_le_exp.mpr (neg_le_neg deep)).trans_lt (by change r₀<2*r₀;linarith only [rpos])
  let U:D→ℝ:=fun x=>h (Real.exp (-(e i x.val.2.val).1)-ρ)
  have signed (x:D)(hx:x∈interior D₀):
      c30rTod6ActualSignedBarrierTestAtTheChosenTrueFillingParameter W ss old terminal (e i) h ρ x (j x):=by
    have xD:x∈D₀:=interior_subset hx
    have xi:x.val.2∈R.side i:=by rw [side];exact xD.1
    have xj:x∈(C.chart (j x)).source:=(chart x) ▸ A'.memSource x
    by_cases low:d x.val.2<R.lo i
    · obtain ⟨⟨k,a⟩,tag₀,pure⟩:=(c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R i x xi).1 low
      have ki:k=i:=by rw [tag] at tag₀; exact tag₀
      subst k
      let n:Σk,J k:=⟨i,a⟩
      have ni:R.label n=i:=by rw [tag]
      have readR:=c30rTod5_the_whole_original_signed_terminal_chart_reads_its_own_even_barrier_height_through_the_join
        e c bcut p θ X L A dom rd n (P.gapUnits i) (2*r₀) (P.gapUnitsPos i) br ps prad h hC even
      have nonflat:P.kind (R.label n)≠.asymptoticallyFlat:=by
        rw [ni,kind]
        intro e
        cases e
      apply c30rTod5_the_same_true_even_height_has_both_current_pure_cap_barrier_tests_in_any_actual_original_solver_chart
        N Qe P W ss hs old terminal n (install n) nonflat (ni.symm ▸ clock)
        (2*r₀) h pay hC x pure (j x) xj U
      · dsimp only
        rw [ni];exact readR.1
      · dsimp only
        rw [ni,scale,kind]
        simp only [if_false,reduceCtorEq]
        intro r rr
        have a:=rad r rr
        exact ⟨a.1,⟨a.2.1,a.2.2.1⟩,a.2.2.2⟩
      · exact angular a
    · obtain ⟨k,G,f,z,δ,σ,t,μ,dp,mp,zp,sig,xk,Fz,ju,room,atR,raw,events,price⟩:=germs x hx (le_of_not_gt low)
      obtain ⟨gapOk,hDiff⟩:=posForm.2 (δ*z 1) atR
      have rr:=W.c30rTod6_the_same_clipped_or_unclipped_end_point_and_its_own_signed_orbit_radius_return_both_comparisons_in_every_actual_solver_room
        ss hs old terminal (e i) x k (j x) G f z h δ ρ (3*ε/16) (2*r₀) (B₀-r₀^(-(1/2:ℝ)))
        1 (1/2) σ t μ dp mp zp sig true price room ju gapOk hDiff
      refine rr xk xj Fz ?_ fixedForm events
      simp only [if_true,inv_one,one_pow,one_smul]
      exact raw
  have ab:b<c i:=by have l:0<Real.log 4:=Real.log_pos (by norm_num);linarith only [l,late]
  have hRange (r:ℝ)(hr:r∈Icc ρ r₀):h (r-ρ)≤B₀+17*r^(-(1/2:ℝ)):=by
    simpa only [if_true] using rangeW r hr
  have all:=tod5ExtremeActualSignedRimComparison N Qe B e er de sep c φ X A L R band W ss hs old terminal i b ((le_max_right _ _).trans early.le) ab
    (P.gapUnits i) (P.gapUnitsPos i) gap h (2*r₀) B₀ (by linarith only [rpos]) hC even hB (fun r=>B₀+17*r^(-(1/2:ℝ))) hRange A' F base u solved inv j chart read rimBound signed
  intro x hx
  exact (all x hx).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_original_extreme_reference_sphere_controls_the_same_solved_height_by_its_true_inverse_square_root_power_on_both_filled_pages_at_each_parameter

