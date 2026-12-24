import C30RTod5TheExactCentralHitOfTheSameTrueExtremeRoofTurnsLocalUniformSlopeDecayIntoTheNativeOldInnerLapseTraceR2
import C30RTod5OneActualExtremePhysicalWindowOfTheOldGraphAutomaticallyPaysTheWholeUniformLocalSlopePressureAndMaximalWeakBookR2
import C30RTod5TheGenuineAlreadySolvedExtremeOldRoofWithItsOwnOriginalMetricPricesHasAllThreeNativeFirstSlopesUniformlyVanishingOnOneRealInteriorBallR2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap Metric TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- With the already selected physical writer and its true late
small roof, the old Jacobi lapse of the one normalized graph
decays uniformly through a genuine open angular neighborhood.
The fixed-angle gradient, pressure, and equation estimates are
all produced here from the same old maximality and metric two
jet; no separate graph estimate is supplied. -/
theorem c30rTod5_the_same_original_old_extreme_roof_in_its_measured_actual_physical_room_pays_one_uniform_local_Jacobi_lapse_trace_with_no_external_graph_gradient
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(one:N.a=1)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (Kₐ:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:Kₐ.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a:OpenPartialHomeomorph Y Ω)
    (P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (P0:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (F0:∀y,Φ (y,0)=y)(Fa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (h:ℝ×Y→ℝ)(σ d₀:ℝ)
    (read:∀p∈e.target,d₀<p.1→
      h (p.1,Φ (P (σ*u (e.symm p)) p.2,Real.exp (-p.1)*(σ*u (e.symm p))))=
        σ*u (e.symm p))
    (X:ℝ→E→M)(T:ℝ→E→E)(r₀:H.actualOutsideOpen)
    (U:Set V)(Uo:IsOpen U)(W:Set E)(Wo:IsOpen W)(y:Y)(ya:y∈a.source)
    (η b l B B₁ ν D:ℝ)
    (ηp:0<η)(bp:0<b)(lp:0<l)(B0:0≤B)(B₁0:0≤B₁)(νp:0<ν)(D0:0≤D):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let p:=endUnitAxis 0+(a y).1•endUnitAxis 1+(a y).2•endUnitAxis 2
    let sₒ:=restMassActualOriginalGraphSection H τ N u
    let d:=fun ε (x:V)=> -Real.log (ε*x 0)
    let α:=fun x:V=>a.symm (x 1,x 2)
    let w:=fun ε x=>ε*h (d ε x,α x)
    let j:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
    let q:=fun ε (x:V)=>e.symm (d ε x,P (-(w ε x/ε)) (Φ (α x,-(x 0*w ε x))))
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    p∈U→actualAxisRepack.symm (0,p)∈W→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ sₒ→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    (∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) W∧MapsTo (X ε) W H.outside ∧
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W)∧
      (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈W,‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B)∧
      ∀z∈W,(G ε z).det≤ -ν ∧ (G ε z).transpose=G ε z ∧
        (∃L:E≃L[ℝ]E,∀v w,chartB (G ε) z v w=graphMinkowskiPair (L v) (L w)) ∧
        b^2≤ -G ε z 0 0 ∧ l≤graphActualClockSquare (G ε) (axisRead 0) z ∧
        graphMatrixPrice (G ε z)⁻¹ B₁ ∧ ‖(G ε z)⁻¹‖≤B₁ ∧
        mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z) ∧
        |T ε z 0|≤ε ∧ ‖T ε z‖≤D)→
    (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (w ε) U∧∀x∈U,j ε x∈W→X ε (j ε x)=sₒ (q ε x))→
    (∀b>0,∃η₀>0,∀ε∈Ioo (0:ℝ) η₀,∀x∈U,|w ε x|≤b)→
    let ζ:=c30rTod5ActualExtremeOldCentralAlpha e P Φ u σ;
    ∀b>0,∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃ρ>0,∀p∈e.target,
      ζ p∈O→Real.exp (-p.1)<ρ→|Kₐ.N (e.symm p)|<b:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro p sₒ d α w j q G pU pW us ss old ambient roofs small ζ
  let n:=fun ε x=>stationaryGraphNormalCoord (G ε) (actualGraphVerticalPhysicalSlope (w ε)) (j ε x)
  have original(ε:ℝ)(ep:ε∈Ioo (0:ℝ) η)(z:E)(zw:z∈W):= (ambient ε ep).2.2.2.2 z zw
  obtain ⟨K,Kc,Kv,KW,r,rp,η₁,η₁p,η₁η,R,R0,m,mp,reg⟩:=
    c30rTod5_the_same_old_maximal_graph_and_its_real_small_extreme_roof_pay_all_local_nonautonomous_equation_inputs_after_one_fixed_buffer_choice
      N Qe u X r₀ w U Uo p pU W Wo pW η b l B B₁ ηp bp lp B0 B₁0
      us old (fun ε ep=>⟨(ambient ε ep).1,(ambient ε ep).2.1⟩)
      (fun ε ep=>⟨(roofs ε ep).1,fun x hx hz=>⟨q ε x,(roofs ε ep).2 x hx hz⟩⟩)
      (fun ε ep=>(ambient ε ep).2.2.1)
      (fun ε ep z hz=>by
        have h:=original ε ep z hz
        exact ⟨h.1.trans_lt (neg_lt_zero.mpr νp),h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
      (fun ε ep=>(ambient ε ep).2.2.2.1) small
  obtain ⟨s,sp,sU⟩:=Metric.isOpen_iff.mp Uo p pU
  let rA:=min r s
  have rAp:0<rA:=lt_min rp sp
  have rU:ball p rA⊆U:=(ball_subset_ball (min_le_right _ _)).trans sU
  have rr:ball p rA⊆ball p r:=ball_subset_ball (min_le_left _ _)
  have eη{ε:ℝ}(h:ε∈Ioo (0:ℝ) η₁):ε∈Ioo (0:ℝ) η:=⟨h.1,h.2.trans_le η₁η⟩
  obtain ⟨r₁,r₁p,dec⟩:=
    c30rTod5_the_same_genuine_old_extreme_roof_weak_equation_and_small_height_force_vanishing_of_all_three_own_first_columns_on_a_fixed_true_inner_ball
      G w W K Wo KW Kv p rA η₁ R m B B₁ ν rAp η₁p R0 mp B0 B₁0 νp
      (fun ε e1=>(ambient ε (eη e1)).2.2.1)
      (fun ε e1 i j n hn z hk=>(ambient ε (eη e1)).2.2.2.1 i j n hn z (KW hk))
      (fun ε e1 z hk=>by
        have h:=original ε (eη e1) z (KW hk)
        have g0:G ε z 0 0<0:=by have p:=sq_pos_of_pos bp;linarith only [p,h.2.2.2.1]
        obtain ⟨L,Lread⟩:=h.2.2.1
        have coframe (v w:E):actualFillingPair4 (G ε z) v w=graphMinkowskiPair (L v) (L w):=by
          have pair:chartB (G ε) z v w=actualFillingPair4 (G ε z) v w:=by
            rw [chartB_eval,actualFillingPair4]
            simp only [Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            apply Finset.sum_congr rfl;intro i _
            apply Finset.sum_congr rfl;intro j _
            have swap:G ε z j i=G ε z i j:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) h.2.1
            rw [swap];ring
          exact pair.symm.trans (Lread v w)
        exact ⟨h.2.2.2.2.2.2.1,h.1,h.2.1,g0,⟨L,coframe⟩⟩)
      (fun ε e1=>(reg ε e1).1.mono rr)
      (fun ε e1 x hx=>(reg ε e1).2.1 x (rr hx))
      (fun ε e1 φ fs fc hφ=>(reg ε e1).2.2 φ fs fc (hφ.trans rr))
      (fun b bp=>by
        obtain ⟨η₀,η₀p,h⟩:=small b bp
        exact ⟨η₀,η₀p,fun ε ep x hx=>h ε ep x (rU hx)⟩)
  let S₀:=ball p (min rA r₁)
  have Sr:S₀⊆ball p rA:=ball_subset_ball (min_le_left _ _)
  have S₁:S₀⊆ball p r₁:=ball_subset_ball (min_le_right _ _)
  change ∀b>0,∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃ρ>0,∀q∈e.target,
    ζ q∈O→Real.exp (-q.1)<ρ→|Kₐ.N (e.symm q)|<b
  exact c30rTod5_the_exact_fixed_alpha_center_returns_every_deep_original_point_with_the_small_lapse_of_its_own_actual_old_graph
    N one Kₐ tag e a P Φ P0 Pa F0 Fa h σ d₀ read X T (ball p rA) S₀ isOpen_ball isOpen_ball Sr η₁ m D η₁p mp D0
    us ss
    (fun ε e1=>⟨(reg ε e1).1.mono rr,fun x hx=>by
      have Wz: j ε x∈W:=KW ((reg ε e1).2.1 x (rr hx)).1
      exact ⟨(ambient ε (eη e1)).1.contMDiffAt (Wo.mem_nhds Wz),(roofs ε (eη e1)).2 x (rU hx) Wz⟩⟩)
    (fun ε e1 x hx=>by
      have w:=(reg ε e1).2.1 x (rr (Sr hx))
      have h:=original ε (eη e1) (j ε x) (KW w.1)
      exact ⟨h.2.1,isUnit_iff_ne_zero.mpr (h.1.trans_lt (neg_lt_zero.mpr νp)).ne,w.2.2.2,
        h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩)
    (fun b bp=>by
      obtain ⟨η₀,η₀p,_,p⟩:=dec b bp
      exact ⟨η₀,η₀p,fun ε ep x hx i=>p ε ep x (S₁ hx) i⟩)
    y ya (mem_ball_self (lt_min rAp r₁p))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_old_extreme_roof_in_its_measured_actual_physical_room_pays_one_uniform_local_Jacobi_lapse_trace_with_no_external_graph_gradient
