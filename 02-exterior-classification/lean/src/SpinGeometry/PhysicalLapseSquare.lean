import C30RSeatSpin.OriginalADMGrowth
import integration_tod3.PairedFluxActualOriginalUnitErnstFourPrices

/-! Physical scalar identity for the lapse before normalization, computed
from the actual Ernst and electromagnetic potentials, not prescribed model
fields or a signed Maxwell energy equation. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux StationaryRicci Complex
open scoped Topology ContDiff Manifold
noncomputable section

theorem ernst_reciprocals_recover_the_true_lapse_square (E F:ℂ) (hu:(1-E)/2≠0) :
    let u:=(1-E)/2
    let P:=u⁻¹-1
    let C:=F/u
    P.re^2+(-P.im)^2+C.re^2+C.im^2-1=(E.re+Complex.normSq F)/Complex.normSq u := by
  intro u P C
  have nu:Complex.normSq u≠0:=(Complex.normSq_pos.mpr hu).ne'
  have mu:P*u=1-u:=by change (u⁻¹-1)*u=1-u;rw [sub_mul,inv_mul_cancel₀ hu,one_mul]
  have Pn:Complex.normSq P*Complex.normSq u=Complex.normSq (1-u):=by rw [←Complex.normSq_mul,mu]
  have Cn:Complex.normSq C*Complex.normSq u=Complex.normSq F:=by
    change Complex.normSq (F/u)*Complex.normSq u=_
    rw [Complex.normSq_div,div_mul_cancel₀ _ nu]
  have reid:E=1-2*u:=by dsimp only [u];ring
  have R: Complex.normSq (1-u)-Complex.normSq u=E.re:=by
    rw [reid]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
      Complex.mul_re,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,zero_mul,sub_zero]
    ring
  apply (eq_div_iff nu).2
  have norms:P.re^2+(-P.im)^2+C.re^2+C.im^2-1=Complex.normSq P+Complex.normSq C-1:=by
    simp only [Complex.normSq_apply];ring
  rw [norms]
  linear_combination Pn + Cn + R

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem original_positive_lapse_is_the_same_four_reciprocal_norm (H:ClassificationInput (M:=M) (S:=S))
    (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ) (x:SpaceModel) (lp:0<trueOuterErnstLapse H τ O x) :
    let C:=O.A.toPhysicalChart
    let φ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let z:=restTimeWrittenSlice τ x
    let E:=C.ernst φ z
    let F:=C.complexPotential z
    let u:=(1-E)/2
    let P:=u⁻¹-1
    let V:=F/u
    (trueOuterErnstLapse H τ O x)^2=P.re^2+(-P.im)^2+V.re^2+V.im^2-1 := by
  intro C φ z E F u P V
  have lp':0<Real.sqrt (-C.metric z 0 0/Complex.normSq u):=lp
  have hu:u≠0:=by
    intro z
    rw [z,map_zero,div_zero,Real.sqrt_zero] at lp'
    exact (lt_irrefl _ lp')
  have f:E.re+Complex.normSq F= -C.metric z 0 0 :=by
    dsimp [E,F,RestActualStationaryChart.ernst,RestActualStationaryChart.complexPotential]
    simp [Complex.normSq_apply,pow_two]
  change (Real.sqrt (-C.metric z 0 0/Complex.normSq u))^2=_
  rw [Real.sq_sqrt (Real.sqrt_pos.mp lp').le,ernst_reciprocals_recover_the_true_lapse_square E F hu,f]

#print axioms original_positive_lapse_is_the_same_four_reciprocal_norm
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin