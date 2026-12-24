import C30RSeatSpin.TrueRayFieldInputs
import C30RSeatSpin.SignedRadialFrame

/-! All four correctly signed native Ernst/Maxwell equations, with no test
amplitudes. In mass-normalized coordinates the actual coframe ray contraction
of either signed Maxwell field differs from the own logarithmic lapse
derivative by O(1/r), with one coefficient for both signs and all angles. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section

theorem the_actual_normalized_field_rows_pay_both_signed_radial_errors_with_one_integrable_price
    {Z₀:Type*} {f:Filter Z₀} (gC:SpatialCov2) (TV ZV:Z₀→SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,PhysicalPotGradLocalRows gC (TV x) (ZV x) Er Φ β Λ (S x) (E x) (X x) (y x) L):
    ∃C≥0,∀ᶠj in f,∀σ:ℝ,|σ|≤1→
      |dot3 (EStar (S j) (E j) (-(actualWeakErnstP Er (y j)).im)-(σ/2) • cross3 (X j) (S j).c)
          ((actualSpinCoframe (gC (y j))).mulVec (y j).ofLp) -
          fderiv ℝ (Real.log ∘ Λ) (y j) (y j)| ≤ C/‖y j‖:=by
  let r:=fun x=>‖y x‖
  let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
  let η:=fun x=>40*L^2*q x/r x
  let P:=fun z=>(actualWeakErnstP Er z).re
  let b:=fun z=> -(actualWeakErnstP Er z).im
  let a:=fun z=>(actualWeakErnstC Er Φ z).re
  let jP:=fun z=>(actualWeakErnstC Er Φ z).im
  let d:=fun F x=>actualNativeFrameD gC F (y x)
  have L0:0≤L:=zero_le_one.trans Lp
  have lap:∀ᶠx in f,0≤Λ (y x) ∧ Λ (y x)≤L*r x:=src.mono (fun x h=>⟨(div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans h.lower,h.upper⟩)
  obtain ⟨budget,etaL,smallFlux⟩:=actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error r (fun x=>Λ (y x)) L Lp far lap
  have lf:Tendsto (fun x=>Λ (y x)) f atTop:=by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [far.eventually_ge_atTop (2*u),src] with x hr c;linarith only [hr,c.lower]
  have reg:∀ᶠx in f,PhysicalPotGradSmallTiltAt (S x) (E x) (X x) (d Λ x) (d P x) (d b x) (d a x) (d jP x) (Λ (y x)) (b (y x)) (η x) (18*L):=by
    filter_upwards [src,budget,lf.eventually_ge_atTop 1] with x z B hl
    obtain ⟨hr,qp,qr,lq,slope,half⟩:=B
    obtain ⟨G,γ,V,v,xc,w,wp,unit,inv,gg,raise,vs,graph,shift,lapse,pressure,native⟩:=z.graph.chart
    have r0:0<r x:=zero_lt_one.trans_le hr
    have wpL:0<Λ (y x):=zero_lt_one.trans_le hl
    have u0:0≤L*q x/(r x)^2:=by have Q:=zero_le_one.trans qp;positivity
    have sh:=actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison (gC (y x)) G γ V v xc (Λ (y x)) w (S x).n (L*q x/(r x)^2) wpL wp u0 unit inv gg raise (fun i=>(vs i).trans slope) graph shift lapse pressure z.sy z.pos
    have mag:5*Λ (y x)*(L*q x/(r x)^2)≤5*L^2*q x/r x:=by
      calc _≤(5*(L*r x))*(L*q x/(r x)^2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.upper (by norm_num)) u0
           _=_:=by field_simp
    have sh₁:sq3 ((S x).n⁻¹ • X x)≤(5*L^2*q x/r x)^2:=by
      rw [native];exact sh.trans (pow_le_pow_left₀ (by positivity) mag 2)
    exact physical_potgrad_true_jets_pay_the_row_budget gC (y x) Er Φ β (S x) (E x) (X x) Λ L (q x) Lp qp hr qr lq z.hdet z.sy z.pos z.inv z.priced half hl z.lower z.lapse z.re z.first z.second z.square z.ljet z.pjet z.bjet z.ajet z.jjet z.shift sh₁ z.maxwell
  let H:=18*L
  let T:=(160*L^2)^2
  let C:=15*(100*H*T+8*H*(2*H^2+1))
  have hp:1≤H:=by unfold H;linarith only [Lp]
  have hn:0≤H:=zero_le_one.trans hp
  have tn:0≤T:=sq_nonneg _
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  filter_upwards [src,reg,far.eventually_ge_atTop 1,lf.eventually_ge_atTop 1] with j z g hr hl
  intro σ hs
  have rp:0<r j:=zero_lt_one.trans_le hr
  have lp:0<Λ (y j):=zero_lt_one.trans_le hl
  have W:∀i:Ix3,|((actualSpinCoframe (gC (y j))).mulVec (y j).ofLp) i|≤5:=by
    have w:=real_radial_speed_of_a_rank_one_graph ((r j)^2 • gC (y j)) (gC (y j)) 0 (y j).ofLp
      (r j) 1 (r j) rp zero_le_one rp.le (by simp) z.slots
      (fun i=>by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y j) i)
      (fun i k=>by simp [Matrix.smul_apply,smul_eq_mul]) z.sy z.pos
    simpa only [mul_one] using w
  have estimate:=original_signed_Maxwell_projection_differs_from_the_true_log_lapse_derivative_by_its_squared_tilt
    gC Λ (y j) (S j) (E j) (X j) (d P j) (d b j) (d a j) (d (fun x=>(actualWeakErnstC Er Φ x).im) j)
      (b (y j)) (η j) H σ 5 hp hs (by norm_num) z.sy z.pos z.ljet g W
  have qsmall:(q j)^2≤16*r j:=by
    change (4*Real.sqrt (Real.sqrt (r j)))^2≤16*r j
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    nlinarith only [Real.sq_sqrt rp.le,hr,sq_nonneg (Real.sqrt (r j)-1)]
  have es:(η j)^2≤T/r j:=by
    calc _=(40*L^2)^2*(q j)^2/(r j)^2:=by unfold η;ring
         _≤(40*L^2)^2*(16*r j)/(r j)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qsmall (sq_nonneg _)) (sq_nonneg _)
         _=T/r j:=by unfold T;field_simp [rp.ne'] <;> ring
  have sq:Λ (y j)≤(Λ (y j))^2:=by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr hl)]
  have ds:1/(Λ (y j))^2≤2/r j:=(one_div_le_one_div_of_le lp sq).trans ((div_le_div_iff₀ lp rp).mpr (by linarith only [z.lower]))
  calc _≤3*5*(100*H*(η j)^2+4*H*(2*H^2+1)/(Λ (y j))^2):=estimate
       _=15*(100*H*(η j)^2+4*H*(2*H^2+1)*(1/(Λ (y j))^2)):=by ring
       _≤15*(100*H*(T/r j)+4*H*(2*H^2+1)*(2/r j)):=by
         apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤15)
         exact add_le_add (mul_le_mul_of_nonneg_left es (by positivity)) (mul_le_mul_of_nonneg_left ds (by positivity))
       _=C/‖y j‖:=by unfold C r;ring

#print axioms the_actual_normalized_field_rows_pay_both_signed_radial_errors_with_one_integrable_price
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin