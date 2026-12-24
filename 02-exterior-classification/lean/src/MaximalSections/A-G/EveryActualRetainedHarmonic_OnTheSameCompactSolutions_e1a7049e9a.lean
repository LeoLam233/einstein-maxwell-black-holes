import C30RTod5TheSameActualSolvedPositiveSharpFillingPaysVanishingHarmonicOuterFirstDerivativesUniformlyInItsTrueParameterBandR5
import C30RTod5TheSameOriginalHarmonicBaseLapseToleranceIsFixedBeforeChoosingAnyLateCompactFillingCarrier

namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
universe uB
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- The reference sphere is chosen from the earlier common physical
height bound, before choosing the late filling or any positive
parameter solution. The entire genuine nearby Cartesian buffer that
feeds the original harmonic PDE is retained in the same filling. -/
theorem c30rTod5_the_same_actual_late_compact_solutions_pay_their_native_base_lapse_at_every_fixed_far_harmonic_comparison_sphere
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace E M][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) V)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(r₀ B₀:ℝ)(B₀p:0≤B₀)(η:ℝ)(ηp:0<η):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∃R≥1,
    ∀{T:Type uB}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
      (A:ActualSpatialMetricAtlas T)(F:C30RTod5ActualSameFillingSharpFamily A)
      (P:OpenPartialHomeomorph (C30RBase H) T)(s:ℝ),s∈Icc δ (1:ℝ)→
    ∀ (x₀:T)(u:T→ᵇℝ)(q:C30RBase H),q∈k.source→R<‖k q‖→
    ∀c:ℝ,2*‖k q‖<c→
    (∀y∈k.target,‖y‖<c→k.symm y∈P.source)→
    (∀y∈k.target,r₀<‖y‖→‖y‖<c→|u (P (k.symm y))|≤B₀)→
    (∀p∈P.source,∀r∈P.source,r∈(extChartAt CutModel p).source→
       let a:=A.chart (P p)
       let e₀:=extChartAt CutModel p
       P r∈a.source ∧ a (P r)=e₀ r ∧ ∀t:ℝ,
       (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e₀ r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e₀ r)))→
    (∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)→
    C30RTod5ActualNormalizedSharpZero F x₀ s u→
    (∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
       chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))→
    let L:=c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (P q))
    let P₀:=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P q) (u∘(A.chart (P q)).symm)
    0<P₀ ∧ |L^((1:ℝ)/3)/Real.sqrt P₀-(1+s)/2|<η ∧
      ∀i:Ix3,|fderiv ℝ (u∘(P.symm.trans k).symm) (k q) (endUnitAxis i)|≤η:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  obtain ⟨RJ,RJ1,C,C0,space⟩:=
    c30rTod5_every_actual_positive_sharp_zero_pays_the_true_uniform_small_physical_harmonic_first_jet_on_its_original_unchanged_outer_page
      N Qe unit qa qb qψ k eAF B AF δ dp d1 B₀ B₀p
  obtain ⟨RN,_,e,ep,lapse⟩:=
    c30rTod5_the_true_harmonic_base_lapse_tolerance_is_chosen_before_any_actual_late_filling_carrier
      N Qe unit qa qb qψ k eAF B AF δ η dp ηp
  obtain ⟨S,_,_,_,kt,_,_,_,_⟩:=AF
  let m:=max S r₀
  let R:=max (max RJ RN) (max (4*max m 1) (max (2*C/e) (C/η)))
  have RJle:RJ≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have RNle:RN≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have mR:4*max m 1≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have smR:2*C/e≤R:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have nearR:C/η≤R:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨R,RJ1.trans RJle,?_⟩
  intro T _ _ _ _ A F P s ss x₀ u q qK far c lc keep heights reg uc sol lor L P₀
  let x:=k q
  let r:=‖x‖
  have rp:0<r:=(zero_lt_one.trans_le (RJ1.trans RJle)).trans far
  have all(y:V)(hy:y∈ball x (3*r/4)): y∈k.target ∧ k.symm y∈P.source ∧ |u (P (k.symm y))|≤B₀:=by
    rw [mem_ball,dist_eq_norm] at hy
    have ly:r/4<‖y‖:=by
      have h:r≤‖y-x‖+‖y‖:=by
        change ‖x‖≤_
        simpa only [sub_add_cancel,norm_sub_rev x y] using norm_add_le (x-y) y
      linarith only [hy,h]
    have uy:‖y‖<c:=by
      have h:‖y‖≤‖y-x‖+r:=by
        simpa only [sub_add_cancel] using norm_add_le (y-x) x
      linarith only [rp,hy,lc,h]
    have lm:m<‖y‖:=by
      have rr:4*max m 1<r:=mR.trans_lt far
      linarith only [rr,ly,le_max_left m (1:ℝ)]
    have yK:y∈k.target:=by
      rw [kt]
      exact (le_max_left S r₀).trans_lt lm
    exact ⟨yK,keep y yK uy,heights y yK ((le_max_right S r₀).trans_lt lm) uy⟩
  have xx:x∈ball x (3*r/4):=mem_ball_self (by positivity)
  have qP:q∈P.source:=by simpa only [x,k.left_inv qK] using (all x xx).2.1
  have jets(i:Ix3):|fderiv ℝ (u∘(P.symm.trans k).symm) (k q) (endUnitAxis i)|≤C/r:=
    space A F P s ss u x (RJle.trans_lt far) all reg uc sol.2.2.1 sol.2.2.2 lor i
  have s₂:C/r≤e/2:=by
    have t:2*C/e<r:=smR.trans_lt far
    exact ((div_lt_iff₀ rp).mpr (show C<e/2*r from by
      have h := (div_lt_iff₀ ep).mp t
      linarith only [h])).le
  have sη:C/r≤η:=by
    apply (div_le_iff₀ rp).mpr
    exact ((div_lt_iff₀ ηp).mp (nearR.trans_lt far)).le.trans_eq (mul_comm _ _)
  have Dv:DifferentiableAt ℝ (u∘(A.chart (P q)).symm) (A.chart (P q) (P q)):=
    ((uc (P q)).contDiffAt ((A.chart (P q)).open_target.mem_nhds
        ((A.chart (P q)).map_source (A.memSource (P q))))).differentiableAt (by simp)
  have Nh:=lapse A F P q qP qK (RNle.trans_lt far) s ss
    (fun z zP zE=>(reg q qP z zP zE).2) u Dv (fun i=>(jets i).trans s₂)
  exact ⟨Nh.1,Nh.2,fun i=>(jets i).trans sη⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_late_compact_solutions_pay_their_native_base_lapse_at_every_fixed_far_harmonic_comparison_sphere
