import integration_tod3.SpinActualTheOldOneTwentyFourthLossAndEveryActualLogPriceGiveOneExplicitSubcriticalQuarticNormalizingScaleForTheUnscaledRim
import integration_tod3.SpinActualTheTrueWrittenMaxwellVectorErrorAgainstTheOriginalHeightGradientPaysTheEntireUnscaledRimAndItsDerivativeBound
import integration_tod3.SpinActualOuterTrueEPlusConnected

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7600000

structure ActualOriginalWeakGraphForSharpSpinRimAt
    (h:SpinRealMatrix) (ell₁ n:ℝ) (X:V3) (A r:ℝ):Prop where
  chart:∃(G γ:SpinRealMatrix) (V v Xcart:V3) (w:ℝ),0<w ∧ IsUnit γ.det ∧ (∀i j,|(γ⁻¹) i j|≤2) ∧
    γ=ell₁^2 • G ∧ G.mulVec v=V ∧ (∀i,|V i|≤A*r^(-(2:ℝ)+1/24)) ∧
    (∀i j,h i j=G i j-V i*V j) ∧ Xcart=(-(ell₁*w^2)) • v ∧ n=ell₁*w ∧
    (1-dot3 V v)*w^2=1 ∧ X=(actualSpinCoframe h).mulVec Xcart

structure ActualOriginalCartesianMaxwellAndErnstRowsAt
    {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
    (p:M) (T Z:RestActualSpatialDivergenceField A) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L:ℝ):Prop where
  hdet:IsUnit (A.metric p y).det
  sy:∀i j,A.metric p y i j=A.metric p y j i
  pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (A.metric p y) v
  slots:∀i j,|(‖y‖^2 • A.metric p y) i j|≤2
  inv:∀i j,|((‖y‖^2 • A.metric p y)⁻¹) i j|≤2
  priced:ActualOuterErnstFourRealPrices Er Φ β L y
  lower:‖y‖/2≤Λ y
  upper:Λ y≤L*‖y‖
  lapse:Λ y≤S.n
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (A.metric p y) (Λ y) S.n X L ‖y‖
  re:S.p=(actualWeakErnstP Er y).re
  first:S.a=(actualWeakErnstC Er Φ y).re
  second:S.j=(actualWeakErnstC Er Φ y).im
  square:(fun x=>(Λ x)^2)=ᶠ[𝓝 y] fun x=>(actualWeakErnstP Er x).re^2+(-(actualWeakErnstP Er x).im)^2+(actualWeakErnstC Er Φ x).re^2+(actualWeakErnstC Er Φ x).im^2-1
  ljet:DifferentiableAt ℝ Λ y
  pjet:DifferentiableAt ℝ (fun x=>(actualWeakErnstP Er x).re) y
  bjet:DifferentiableAt ℝ (fun x=> -(actualWeakErnstP Er x).im) y
  ajet:DifferentiableAt ℝ (fun x=>(actualWeakErnstC Er Φ x).re) y
  jjet:DifferentiableAt ℝ (fun x=>(actualWeakErnstC Er Φ x).im) y
  shift:sq3 X-S.n^2= -((Λ y)^2)
  maxwell:let d:=fun f=>actualNativeFrameD (A.metric p) f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=S.n • S.E₁-cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:(T.vector p y).ofLp=(actualSpinFrame (A.metric p y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:(Z.vector p y).ofLp=(actualSpinFrame (A.metric p y)).mulVec (cross3 X S.c)

theorem actual_spin_the_real_four_original_fields_and_the_weak_graph_slope_produce_both_the_full_unscaled_vector_error_and_the_uniform_integrable_radial_price
    {M Z₀:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M} {f:Filter Z₀}
    (p:M) (T Z:RestActualSpatialDivergenceField A) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,ActualOriginalCartesianMaxwellAndErnstRowsAt p T Z Er Φ β Λ (S x) (E x) (X x) (y x) L):
    Tendsto (fun x=>Λ (y x) • actualPhysicalTransportNativeEPlus T Z p (y x)-actualNativeFrameD (A.metric p) Λ (y x)) f (𝓝 0) ∧
      ∃K≥0,∀ᶠx in f,|actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus T Z p) (y x) (y x)/2-1|≤K*((1+Real.log ‖y x‖)/‖y x‖):=by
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
  have real:∀ᶠx in f,actualPhysicalTransportNativeEPlus T Z p (y x)=EPlus (S x) (E x) (X x) (b (y x)):=src.mono (fun x z=>actual_physicalTransportNativeEPlus_reads_same_book_slot T Z p (y x) (S x) _ (E x) (X x) z.sy z.pos z.Ereal z.Zreal)
  have limit:=actual_spin_both_real_signed_original_Maxwell_fields_converge_to_the_actual_lapse_gradient_at_unscaled_flux_accuracy S E X (d Λ) (d P) (d b) (d a) (d j) (fun x=>Λ (y x)) (fun x=>b (y x)) η (18*L) (by linarith only [Lp]) lf smallFlux reg 1 (by norm_num)
  refine ⟨limit.congr' (real.mono (fun x hx=>by dsimp only;rw [hx];rfl)),96*(18*L)*5*(40*L^2)+6*L+2*(4*L^2+L+1),by positivity,?_⟩
  filter_upwards [src,budget,real,etaL.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with x z t e h
  obtain ⟨r1,_,_,lq,_,_⟩:=t
  have rp:0<r x:=zero_lt_one.trans_le r1
  have ll:0≤1+Real.log (r x):=by linarith only [Real.log_nonneg r1]
  have sm:40*L^2*(1+Real.log (r x))/r x≤1/4:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lq (by positivity)) rp.le).trans h
  have aux:L≤40*L^2:=by nlinarith only [Lp,mul_nonneg L0 (sub_nonneg.mpr Lp)]
  have ppos:r x/2≤(S x).p:=by
    have a₁:=z.priced.1
    change |(actualWeakErnstP Er (y x)).re-r x|≤L*(1+Real.log (r x)) at a₁
    rw [←z.re] at a₁
    have h1:L*(1+Real.log (r x))/r x≤1/4:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right aux ll) rp.le).trans sm
    have h2:=(div_le_iff₀ rp).mp h1
    have a2:=(abs_le.mp a₁).1
    change _≤(S x).p-r x at a2
    linarith only [a2,h2,rp]
  have phys: (S x).p=P (y x) ∧ (S x).a=a (y x) ∧ (S x).j=j (y x) ∧ r x/2≤Λ (y x) ∧ r x/2≤(S x).p ∧ Λ (y x)≤(S x).n ∧
      (Λ (y x))^2=(S x).p^2+(b (y x))^2+(S x).a^2+(S x).j^2-1 ∧ sq3 (X x)-(S x).n^2= -((Λ (y x))^2) ∧ _:=⟨z.re,z.first,z.second,z.lower,ppos,z.lapse,by rw [z.re,z.first,z.second];exact z.square.eq_of_nhds,z.shift,z.maxwell⟩
  have price:=actual_outer_signed_radial_log_from_same_registered_comparison (A.metric p) (y x) Er Φ β (S x) (E x) (X x) (Λ (y x)) L Lp r1 z.hdet z.sy z.pos z.slots z.inv sm z.priced phys
  rw [actual_spin_native_electric_reads_moving_vector,e]
  change |2*_ /2-1|≤_
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  simpa only [mul_div_assoc] using price

#print axioms actual_spin_the_real_four_original_fields_and_the_weak_graph_slope_produce_both_the_full_unscaled_vector_error_and_the_uniform_integrable_radial_price
end
end EMClassification.Tod3.SpinEnd