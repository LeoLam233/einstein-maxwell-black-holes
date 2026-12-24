import C30RTod5TheSamePhysicalSharpOuterMatrixPaysItsNormalizedCartesianComparisonPricesAtEveryActualFarCenterOnTheWholePositiveBandR4
import C30RTod5TheTrueNormalizedCartesianFormItselfPaysTheWholeLogarithmicClockLorentzFrameAndWeightedReserveBeforeThePhysicalGraphR3
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

private theorem actualHarmonicTrueAxisJetOrders (f:V→ℝ)(y:V)(fs:ContDiffAt ℝ ∞ f y) :
    (∀ k:Ix3,|graphDir (endUnitAxis k) f y|≤‖iteratedFDeriv ℝ 1 f y‖) ∧
    ∀ k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) y|≤
      ‖iteratedFDeriv ℝ 2 f y‖ := by
  have ax (k:Ix3) : ‖endUnitAxis k‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one _
  constructor
  · intro k
    rw [norm_iteratedFDeriv_one]
    change |fderiv ℝ f y (endUnitAxis k)|≤‖fderiv ℝ f y‖
    simpa only [Real.norm_eq_abs,ax k,mul_one] using (fderiv ℝ f y).le_opNorm (endUnitAxis k)
  · intro k l
    let T:(V→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)
    have fd:DifferentiableAt ℝ (fderiv ℝ f) y:=
      (fs.fderiv_right (m:=1) (by simp)).differentiableAt (by norm_num)
    let v:Fin 2→V:=![endUnitAxis l,endUnitAxis k]
    have v₀:v 0=endUnitAxis l:=rfl
    have v₁:v 1=endUnitAxis k:=rfl
    have h:= (iteratedFDeriv ℝ 2 f y).le_opNorm v
    rw [Fin.prod_univ_two,v₀,v₁,ax l,ax k,one_mul,mul_one] at h
    rw [iteratedFDeriv_two_apply,v₀,v₁,Real.norm_eq_abs] at h
    change |fderiv ℝ (T∘fderiv ℝ f) y (endUnitAxis l)|≤_
    rw [fderiv_comp y T.differentiableAt fd,T.fderiv]
    exact h

set_option maxHeartbeats 0 in
/-- On a fixed positive band, the actual original asymptotically flat
canonical tensor in its own genuine Cartesian end pays all prices of
the same true logarithmic comparison wall. There is no extra regularity,
ambient cone, or weighted reserve left to assume of the far graphs. -/
theorem c30rTod5_the_actual_positive_band_sharp_harmonic_end_owns_one_complete_true_logarithmic_comparison_room_at_every_far_center
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace E M][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) V)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1):
    let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) ((1:ℝ)+1)
    let X:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let B₀:=fun (s:ℝ)(y:V)=>restMassActualNativeSpacetimeTensorPull X
      (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let u:=fun (s:ℝ)(i:Ix4)=>c30rAFSharpLengthUnit s*c30rAFSharpUnit s i
    ∃R≥1,∃a b C L:ℝ, 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀q:V,R<‖q‖→∀s∈Icc δ (1:ℝ),
      let G:=c30rTod5HarmonicLogWrittenMetric
        (fun (x:V) (i j:Ix4)=>u s i*u s j*B₀ s (actualGraphOuterDilation q (‖q‖/128) x) i j)
      (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧
      (∀z∈W,(G z).transpose=G z ∧
        ∃J:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (J v) (J w)) ∧
      ∀z∈K,(G z).det<0 ∧ (1/2:ℝ)≤ -G z 0 0 ∧ C30RLead14OriginalWeightedReserve G φ z a b C L:=by
  intro K W φ X B₀ u
  obtain ⟨η,ηp,a,b,C,L,a0,b0,c0,L0,wall⟩:=
    c30rTod5_the_true_normalized_cartesian_buffer_pays_its_genuine_logarithmic_wall_complete_lorentz_frame_and_joint_weighted_price
  let f (n:ℕ) (hp:0<n):=
    c30rTod5_each_fixed_positive_parameter_band_has_one_real_normalized_cartesian_far_room_with_uniform_small_actual_spatial_derivatives
      N Qe unit qa qb qψ k eAF B AF δ dp d1 η ηp n hp
  obtain ⟨R₁,R₁1,A₁,A₁0,S₁⟩:=f 1 (by decide)
  obtain ⟨R₂,_,A₂,A₂0,S₂⟩:=f 2 (by decide)
  let R:=max (max R₁ R₂) (max A₁ A₂)
  refine ⟨R,R₁1.trans ((le_max_left _ _).trans (le_max_left _ _)),a,b,C,L,a0,b0,c0,L0,?_⟩
  intro q late s hs G
  have q1:1<‖q‖:=R₁1.trans_lt (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt late)
  have qp:0<‖q‖:=zero_lt_one.trans q1
  let O:=ball (0:V) 64
  let g:V→Mat:=fun x i j=>u s i*u s j*B₀ s (actualGraphOuterDilation q (‖q‖/128) x) i j
  have g1:=S₁ q (((le_max_left _ _).trans (le_max_left _ _)).trans_lt late) s hs
  have g2:=S₂ q (((le_max_right _ _).trans (le_max_left _ _)).trans_lt late) s hs
  have af(i j:Ix4): c30rTod5ActualTimeSpatialBlock (-1) (1:Matrix Ix3 Ix3 ℝ) i j=originalRestFlatMetric i j:=by
    have a₁ (i:Ix3) : (![1,1,1] : Ix3→ℝ) i = 1 := by fin_cases i <;> rfl
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,Matrix.one_apply,Matrix.diagonal_apply,Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero _),a₁]
  have sy(x:V)(_ : x∈O):(g x).transpose=g x:=by
    ext i j
    let z:=restTimeWrittenSlice 0 (actualGraphOuterDilation q (‖q‖/128) x)
    let v:=fun t:Ix4=>mfderiv STModel STModel X z (eAxis t)
    change u s j*u s i*c30rGlobalSharpTensor Qe s (X z) (v j) (v i) =
      u s i*u s j*c30rGlobalSharpTensor Qe s (X z) (v i) (v j)
    rw [c30rGlobalSharpEval,c30rGlobalSharpEval,actualMetric_symmetry H.g H.lorentz _ (v j) (v i)]
    ring
  have N₁:A₁/‖q‖≤1:=(div_le_iff₀ qp).mpr (by
    rw [one_mul];exact ((le_max_left A₁ A₂).trans (le_max_right _ _)).trans late.le)
  have N₂:A₂/‖q‖≤1:=(div_le_iff₀ qp).mpr (by
    rw [one_mul];exact ((le_max_right A₁ A₂).trans (le_max_right _ _)).trans late.le)
  apply wall g g1.1 sy
  · intro y hy i j
    change |g y i j-originalRestFlatMetric i j|≤η
    rw [←af i j]
    exact (g1.2 y hy i j).1.le
  · intro y hy i j
    let f:=fun x=>g x i j
    have s:ContDiffAt ℝ ∞ f y:=(g1.1 i j).contDiffAt (isOpen_ball.mem_nhds hy)
    obtain ⟨first,second⟩:=actualHarmonicTrueAxisJetOrders f y s
    exact ⟨fun k=>(first k).trans ((g1.2 y hy i j).2.trans N₁),
      fun k l=>(second k l).trans ((g2.2 y hy i j).2.trans N₂)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_band_sharp_harmonic_end_owns_one_complete_true_logarithmic_comparison_room_at_every_far_center
