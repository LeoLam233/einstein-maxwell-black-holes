import C30RTod5TheActualSmallQuadraticWallPaysItsThreeClockJetsOnEveryOwnRealComparisonCubeWithoutAnyJointParameterProofR3
import C30RTod5TheMeasuredExtremeCoordinateAndClockJetsPayOneUniformWeightedComparisonReserveAtEveryTrueMovingInteriorCenterR2
import C30RTod5TheAlreadyMeasuredInverseExtremeClockKeepsAUniformTemporalMarginForItsOwnSmallFixedSpatialWallR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- Choose one clock aperture from the true inverse bound and affine
time square before selecting any graph or center. Each of the same
small quadratic walls is then temporal and has the same weighted
reserve at every actual event in its own physical cube. -/
theorem c30rTod5_every_center_of_the_same_extreme_physical_metric_family_gets_one_uniform_small_wall_width_and_its_full_ambient_reserve
    {I:Type*}(F:Set I)(G:I→Cov2)(W K:Set E)(S:Set V)(Wo:IsOpen W)(KW:K⊆W)
    (r B b l:ℝ)(rp:0<r)(B0:0≤B)(b0:0≤b)(lp:0<l)
    (gS:∀e∈F,∀i j,ContDiffOn ℝ ∞ (fun z=>G e z i j) W)
    (pG:∀e∈F,∀i j,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun w=>G e w i j) z‖≤B)
    (pI:∀e∈F,∀z∈K,graphMatrixPrice (G e z)⁻¹ b)
    (time:∀e∈F,∀z∈K,l≤graphActualClockSquare (G e) (axisRead 0) z):
    ∃η>0,∃a≥0,∃C≥0,
      let Φ:=c30rTod5OriginalSmallExtremeClock (η*r/12) r;
      (∀p:V,ContDiff ℝ ∞ (Φ p)) ∧
      ∀e∈F,∀p∈S,∀z∈K,(∀i:Ix3,|z i.succ-p i|≤r)→
        l/2≤graphActualClockSquare (G e) (Φ p) z ∧
        C30RLead14OriginalWeightedReserve (G e) (Φ p) z a b C (l/2):=by
  obtain ⟨η,ηp,ap⟩:=
    c30rTod5_one_true_inverse_square_margin_and_inverse_matrix_price_supply_a_uniform_small_spatial_wall_aperture b l b0 lp
  let Φ:=c30rTod5OriginalSmallExtremeClock (η*r/12) r
  let W₀ (a:I×V):Set E:=K∩{z|∀i:Ix3,|z i.succ-a.2 i|≤r}
  have read(a:I×V)(aF:a∈F×ˢS)(z:E)(zK:z∈W₀ a):
      l/2≤graphActualClockSquare (G a.1) (Φ a.2) z:=by
    obtain ⟨_,_,_,_,_,_,_,_,cov,_,_⟩:=
      c30rTod5_one_fixed_small_physical_wall_of_the_actual_extreme_zoom_has_its_whole_compact_buffer_and_true_clock_derivative
        a.2 r η rp ηp
    exact ap (G a.1) (Φ a.2) z (pI a.1 aF.1 z zK.1) (time a.1 aF.1 z zK.1) (cov z zK.2)
  obtain ⟨fs,C,C0,cp⟩:=
    c30rTod5_the_same_explicit_small_clock_wall_has_uniform_native_three_jet_prices_on_every_one_of_its_own_physical_comparison_cubes r η rp ηp
  obtain ⟨a,a0,paid⟩:=
    c30rTod5_one_measured_spacetime_and_clock_jet_price_is_a_uniform_weighted_reserve_at_all_real_old_graph_centers
      (fun a:I×V=>G a.1) (fun a=>Φ a.2) (F×ˢS) W₀ W Wo (fun a z hz=>KW hz.1)
      B b C (l/2) B0 b0 C0 (half_pos lp)
      (fun a ha=>gS a.1 ha.1) (fun a ha i j k hk z hz=>pG a.1 ha.1 i j k hk z hz.1)
      (fun a ha z hz=>pI a.1 ha.1 z hz.1) read
      (fun a _ z hz=>(cp a.2 z hz.2).1)
      (fun a _ z hz=>(cp a.2 z hz.2).2.1)
      (fun a _ z hz=>(cp a.2 z hz.2).2.2)
  exact ⟨η,ηp,a,a0,C,C0,fs,fun e he p hp z hz pr=>
    ⟨read (e,p) ⟨he,hp⟩ z ⟨hz,pr⟩,paid (e,p) ⟨he,hp⟩ z ⟨hz,pr⟩⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_center_of_the_same_extreme_physical_metric_family_gets_one_uniform_small_wall_width_and_its_full_ambient_reserve
