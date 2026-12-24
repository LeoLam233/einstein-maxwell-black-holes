import C30RSeatSpin.OriginalPhysicalTheSameCanonicalRankNormalIsTheActualM177ContactNormalOnTheUncutZeroGraphR5
import C30RSeatHorizontalPhysicalExhaustion
import TOD4_TOD5_GRAPH_ACTUAL_THE_NATIVE_MARKED_LOG_RADIUS_COLLARS_LEAVE_ONE_COMPACT_CORE_AND_EXACT_OPEN_INITIAL_AND_FINAL_SWITCHING_WINDOWS_R4

namespace EMClassification.Tod4

open Set Function Topology Tod3.RestHarmonic Tod3.StationaryTransform
open Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

local notation "Q" => C30RBase H

/-- The Killing lapse of the actual M177/Gauss normal on the very same
uncut section. Its physical spacetime metric, normal, and generator are
exactly the ones appearing in the original paired Dirac geometry. -/
def c30rTod2ActualFinalCanonicalGaussKillingLapse
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(p:Q):ℝ:=by
  let σ:Q→H.actualOutsideOpen:=fun q=>D.product (u q,q)
  let ν:=c30rTod5SamePhysicalCanonicalFinalNormal D Qe u
  let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
  exact -(g (σ p).val (ν p) (D.a⁻¹ • H.T (σ p).val))

/-- The scalar measured on the physical cofinal graph is read by the
Gauss normal on the same original event, with no clock or orientation
replacement. This simultaneously supplies the unit, orthogonal, and
strictly spacelike tangent slots needed by the forward recognition. -/
theorem c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (u q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let ν:=c30rTod5SamePhysicalCanonicalFinalNormal D Qe u
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel RModel ∞ u →
    (∀p,c30rZeroPhysicalGraphLaw D Qe p (c30rNativeHeight H u p)) →
    ContMDiff CutModel STModel ∞ σ ∧ (∀p,H.actualOrbitProjection (σ p)=p) ∧
      (∀p,g (κ p) (ν p) (ν p)= -1) ∧
      (∀p v,g (κ p) (ν p) (mfderiv CutModel STModel κ p v)=0) ∧
      (∀p v,v≠0→0<g (κ p) (mfderiv CutModel STModel κ p v) (mfderiv CutModel STModel κ p v)) ∧
      ∀p,
        let read:=c30rPhysicalReadout D Qe 0 u p
        let n:=c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe u p
        n=c30rScaledPhysicalLapse 0 read.2.1 read.2.2 ∧
          0<n ∧ n≤knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ p:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ ν g us law
  obtain ⟨σs,proj,nu,orth,sp,normal⟩:=
    c30rTod5_the_same_original_rank_normal_is_the_actual_positive_contact_normal_and_pays_the_M177_spacelike_Gram
      D Qe unit qa qb qψ u gap us law
  refine ⟨σs,proj,nu,orth,sp,?_⟩
  intro p
  let w:=c30rNativeHeight H u p
  let z:=c30rHeightPoint w (c30rModelCenter H p)
  let L:=c30rSourceL D Qe p 0 z
  let P:=stationaryGraphPressure (c30rGSharpFromOriginal D Qe p 0) (c30rHeightSlope w) z
  have ep:c30rSourceRoom D p z=(D.product (u p,p)).val:=c30rSourceRoom_reads_graph_event D p u
  have pos:0<L:=
    c30rTrueGlobalLPositive Qe 0 ⟨le_rfl,zero_le_one⟩ (c30rSourceRoom D p z)
      (gap _ (ep.symm ▸ (D.product (u p,p)).property))
  have power:L^(-(2/3):ℝ)=L^(1/3:ℝ)/L:=by
    rw [show -(2/3:ℝ)=(1/3:ℝ)-1 by ring,Real.rpow_sub pos,Real.rpow_one]
  have sqrt1:Real.sqrt (1-(0:ℝ)^2)=1:=by norm_num
  have same:L^(-(2/3):ℝ)*(Real.sqrt P)⁻¹=c30rScaledPhysicalLapse 0 L P:=by
    rw [power]
    simp only [c30rScaledPhysicalLapse,sqrt1,one_mul,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  change c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe u p=c30rScaledPhysicalLapse 0 L P ∧
    0<c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe u p ∧
    c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe u p≤knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ p
  have n:=normal p
  simpa only [c30rTod2ActualFinalCanonicalGaussKillingLapse] using (And.intro (n.1.trans same) n.2)

/-- Transfer all measured final inner tails to the actual canonical Gauss
lapse on the earlier original log collar, without requiring a new angle
book, clock change, normal choice, or rate. -/
theorem c30rTod2_the_original_counted_logarithmic_tails_control_the_same_final_Gauss_normal_lapse
    {I:Type*}[Finite I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (C:ActualGraphNativeLogClockCollars Q (Option I))
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (room:∀i,(C.room (some i):Set Q)=(e i).source)
    (depth:∀i,C.depth (some i)=fun p=>(e i p).1)
    (tails:∀i,∀ε>0,∃b:ℝ,∀p∈(e i).source,b≤(e i p).1→
      let a:=c30rPhysicalReadout D Qe 0 u p
      |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<ε):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ u →
    (∀p,c30rZeroPhysicalGraphLaw D Qe p (c30rNativeHeight H u p)) →
    ∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
      |c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe u p|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro us law i ε ep
  have normal:=
    (c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
      D Qe unit qa qb qψ u gap us law).2.2.2.2.2
  obtain ⟨b,tail⟩:=tails i ε ep
  refine ⟨b,fun p hp hd=>?_⟩
  rw [(normal p).1]
  exact tail p (room i ▸ hp) (by simpa only [depth i] using hd)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
#print axioms EMClassification.Tod4.c30rTod2_the_original_counted_logarithmic_tails_control_the_same_final_Gauss_normal_lapse
