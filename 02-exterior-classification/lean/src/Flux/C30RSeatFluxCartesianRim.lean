import _native_ldh_flux_15.C30RSeatFluxEnds
import integration_tod3.SpinActualOneOriginalCartesianADMWindowPaysBothTheUnscaledTrueMaxwellFluxAndTheAngularRadialDiracPriceFromItsRealFields

/-! The selected physical end of §7 in the original mass-unit ADM
chart: the original four Ernst derivatives and the weak graph price,
not an assumed unscaled vector estimate, determine the switched flux.
The tests need only their actual peeling, and the normal can change
arbitrarily with direction. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem physical_cartesian_end_gives_both_scalar_current_limits
    {M Z₀:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M} {f:Filter Z₀}
    (p:M) (T Z:RestActualSpatialDivergenceField A) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,ActualOriginalCartesianMaxwellAndErnstRowsAt p T Z Er Φ β Λ (S x) (E x) (X x) (y x) L)
    (v w:Z₀→ℝ) (ν:Z₀→V3)
    (vp:Tendsto (fun x=>(v x)^2-Λ (y x)) f (𝓝 0)) (wp:Tendsto (fun x=>(w x)^2) f (𝓝 0))
    (up:∀ᶠx in f,sq3 (ν x)=1):
    (∀ᶠx in f,(S x).t*((v x)^2+(w x)^2)≤(v x)^2-(w x)^2) ∧
    Tendsto (fun x=>testCurrent (S x) (E x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x)-
      (2:ℝ) • actualNativeFrameD (A.metric p) Λ (y x)) f (𝓝 0) ∧
    Tendsto (fun x=>dot3 (ν x) (testCurrent (S x) (E x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x))-
      2*dot3 (ν x) (actualNativeFrameD (A.metric p) Λ (y x))) f (𝓝 0) := by
  let r:=fun x=>‖y x‖
  let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
  let η:=fun x=>40*L^2*q x/r x
  let P:=fun z=>(actualWeakErnstP Er z).re
  let b:=fun z=> -(actualWeakErnstP Er z).im
  let a:=fun z=>(actualWeakErnstC Er Φ z).re
  let j:=fun z=>(actualWeakErnstC Er Φ z).im
  let d:=fun F x=>actualNativeFrameD (A.metric p) F (y x)
  have L0:0≤L:=zero_le_one.trans Lp
  have lap:∀ᶠx in f,0≤Λ (y x) ∧ Λ (y x)≤L*r x:=src.mono (fun x h=>⟨(div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans h.lower,h.upper⟩)
  obtain ⟨budget,etaL,smallFlux⟩:=actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error r (fun x=>Λ (y x)) L Lp far lap
  have lf:Tendsto (fun x=>Λ (y x)) f atTop:=by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [far.eventually_ge_atTop (2*u),src] with x hr c;linarith only [hr,c.lower]
  have reg:∀ᶠx in f,ActualOriginalSmallTiltUnscaledMaxwellAt (S x) (E x) (X x) (d Λ x) (d P x) (d b x) (d a x) (d j x) (Λ (y x)) (b (y x)) (η x) (18*L):=by
    filter_upwards [src,budget,lf.eventually_ge_atTop 1] with x z B hl
    obtain ⟨hr,qp,qr,lq,slope,half⟩:=B
    obtain ⟨G,γ,V,v,xc,w,wp,unit,inv,gg,raise,vs,graph,shift,lapse,pressure,native⟩:=z.graph.chart
    have r0:0<r x:=zero_lt_one.trans_le hr
    have wpL:0<Λ (y x):=zero_lt_one.trans_le hl
    have u0:0≤L*q x/(r x)^2:=by have Q:=zero_le_one.trans qp;positivity
    have sh:=actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison (A.metric p (y x)) G γ V v xc (Λ (y x)) w (S x).n (L*q x/(r x)^2) wpL wp u0 unit inv gg raise (fun i=>(vs i).trans slope) graph shift lapse pressure z.sy z.pos
    have mag:5*Λ (y x)*(L*q x/(r x)^2)≤5*L^2*q x/r x:=by
      calc _≤(5*(L*r x))*(L*q x/(r x)^2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.upper (by norm_num)) u0
           _=_:=by field_simp
    have sh₁:sq3 ((S x).n⁻¹ • X x)≤(5*L^2*q x/r x)^2:=by
      rw [native];exact sh.trans (pow_le_pow_left₀ (by positivity) mag 2)
    exact actual_spin_the_true_ADM_Ernst_prices_and_the_original_weak_graph_tilt_imply_the_complete_native_unscaled_Maxwell_row_budget (A.metric p) (y x) Er Φ β (S x) (E x) (X x) Λ L (q x) Lp qp hr qr lq z.hdet z.sy z.pos z.inv z.priced half hl z.lower z.lapse z.re z.first z.second z.square z.ljet z.pjet z.bjet z.ajet z.jjet z.shift sh₁ z.maxwell
  exact outer_actual_normal_flux S E X (d Λ) (d P) (d b) (d a) (d j) ν 
    (fun x=>Λ (y x)) (fun x=>b (y x)) η v w (18*L) (by linarith only [Lp]) lf smallFlux reg vp wp up

#print axioms physical_cartesian_end_gives_both_scalar_current_limits
end
end EMClassification.Tod3.C30RSeatFlux
