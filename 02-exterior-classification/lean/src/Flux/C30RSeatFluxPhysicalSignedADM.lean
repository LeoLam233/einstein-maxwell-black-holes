import _native_ldh_flux_15.C30RSeatFluxPhysicalSign
import _native_ldh_flux_15.C30RSeatFluxUnscaled

/-! Original mass, unscaled scalar current, and the true signs of all four potentials. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
theorem physical_potgrad_true_jets_pay_the_row_budget
    (h:SpatialCov2) (x:SpaceModel) (Er Φ:SpaceModel→ℂ) (β:ℂ) (S:ActualPairSlot) (E X:V3)
    (Λ:SpaceModel→ℝ) (A q:ℝ) (Ap:1≤A) (qp:1≤q) (xp:1≤‖x‖) (qr:q≤‖x‖) (logq:1+Real.log ‖x‖≤q)
    (hdet:IsUnit (h x).det) (sy:∀i j,h x i j=h x j i) (po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (inv:∀i j,|((‖x‖^2 • h x)⁻¹) i j|≤2)
    (priced:ActualOuterErnstFourRealPrices Er Φ β A x) :
    let r:=‖x‖
    let η:=40*A^2*q/r
    let P:=fun z=>(actualWeakErnstP Er z).re
    let b:=fun z=> -(actualWeakErnstP Er z).im
    let a:=fun z=>(actualWeakErnstC Er Φ z).re
    let j:=fun z=>(actualWeakErnstC Er Φ z).im
    let d:=fun f=>actualNativeFrameD h f x
    η≤1/2 → 1≤Λ x → r/2≤Λ x → Λ x≤S.n →
    S.p=P x → S.a=a x → S.j=j x →
    (fun y=>(Λ y)^2)=ᶠ[𝓝 x](fun y=>(P y)^2+(b y)^2+(a y)^2+(j y)^2-1) →
    DifferentiableAt ℝ Λ x → DifferentiableAt ℝ P x → DifferentiableAt ℝ b x → DifferentiableAt ℝ a x → DifferentiableAt ℝ j x →
    sq3 X-S.n^2= -((Λ x)^2) → sq3 (S.n⁻¹ • X)≤(5*A^2*q/r)^2 →
    (d P=S.n • E-cross3 X S.magnetic ∧ d b=(-S.n) • S.magnetic-cross3 X E ∧ d a=(-S.n) • S.E₁+cross3 X S.B₁ ∧ d j=(-S.n) • S.B₁-cross3 X S.E₁) →
    PhysicalPotGradSmallTiltAt S E X (d Λ) (d P) (d b) (d a) (d j) (Λ x) (b x) η (18*A):=by
  intro r η P b a j d small high lower upper pp pa pj G dΛ dP db da dj shear tilt rows
  have r0:0<r:=zero_lt_one.trans_le xp
  have q0:0≤q:=zero_le_one.trans qp
  have A0:0≤A:=zero_le_one.trans Ap
  have n: r/2≤S.n:=lower.trans upper
  obtain ⟨_,bp,ap,jp,pr⟩:=priced
  have lt:0≤1+Real.log r:=by linarith only [Real.log_nonneg xp]
  have lq:1+Real.log r≤r:=logq.trans qr
  have aux:=actual_spin_true_coordinate_scale_fractions_control_the_native_Maxwell_half_and_full_quadratic_prices A q r Ap qp r0
  dsimp only at aux
  have radial (i:Ix3):|x i/r|≤1:=by
    rw [abs_div,abs_of_pos r0,div_le_one₀ r0]
    simpa only [←Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have normD (f:SpaceModel→ℝ) (v:ℝ) (v0:0≤v) (bnd:∀i,|graphDir (endUnitAxis i) f x|≤v):
      sq3 (S.n⁻¹ • d f)≤(9*v)^2:=actual_outer_same_frame_native_derivative_price h f x r S.n v r0 n v0 hdet sy po inv bnd
  have cP (i:Ix3):|graphDir (endUnitAxis i) P x|≤2*A:=by
    have u:|graphDir (endUnitAxis i) P x-x i/r|≤A*(1+Real.log r)/r:=(pr i).1
    have p0:=(abs_add_le (graphDir (endUnitAxis i) P x-x i/r) (x i/r))
    rw [sub_add_cancel] at p0
    have r1:A*(1+Real.log r)/r≤A:=(div_le_iff₀ r0).mpr (mul_le_mul_of_nonneg_left lq A0)
    linarith only [u,p0,r1,radial i,Ap]
  have nB:A*(1+Real.log r)/r≤A*q/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logq A0) r0.le
  have nC:A*(1+Real.log r)/r^2≤A*q/r^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logq A0) (sq_nonneg _)
  have eta0:0≤η:=by dsimp [η];positivity
  have c1:=normD b (A*q/r) (by positivity) (fun i=>((pr i).2.1).trans nB)
  have cb (f:SpaceModel→ℝ) (fc:∀i,|graphDir (endUnitAxis i) f x|≤A*(1+Real.log r)/r^2):sq3 (S.n⁻¹ • d f)≤η^4:=by
    have h1:=normD f (A*q/r^2) (by positivity) (fun i=>(fc i).trans nC)
    have eq:9*(A*q/r^2)≤η^2:=(show 9*(A*q/r^2)=9*A*q/r^2 by ring).trans_le aux.2.2.1
    exact h1.trans ((pow_le_pow_left₀ (by positivity) eq 2).trans_eq (by ring))
  have bq:|b x/S.m|≤2*A*q/r:=by
    rw [abs_div,abs_of_pos S.m_pos]
    apply (div_le_iff₀ S.m_pos).mpr
    have m:r/2≤S.m:=n.trans S.lapse_compare
    have c:|b x|≤A*q:=bp.trans (mul_le_mul_of_nonneg_left logq A0)
    calc _≤A*q:=c
         _=(2*A*q/r)*(r/2):=by field_simp
         _≤_:=mul_le_mul_of_nonneg_left m (by positivity)
  refine ⟨high,upper,⟨eta0,small⟩,?_,shear,?_,rows,tilt.trans (pow_le_pow_left₀ (by positivity) aux.1 2),?_,?_,cb a (fun i=>(pr i).2.2.1),cb j (fun i=>(pr i).2.2.2),?_,?_,bq.trans aux.2.2.2⟩
  · rw [pp,pa,pj];exact G.eq_of_nhds
  · rw [pp,pa,pj];exact actual_outer_same_lambda_square_true_frame_derivative h Λ P b a j x G dΛ dP db da dj
  · exact (normD P (2*A) (by positivity) cP).trans_eq (by ring)
  · apply c1.trans (pow_le_pow_left₀ (by positivity) _ 2)
    exact (show 9*(A*q/r)=9*A*q/r by ring).trans_le aux.2.1
  · rw [pa];exact ap.trans (by linarith only [A0])
  · rw [pj];exact jp.trans (by linarith only [A0])

structure PhysicalPotGradLocalRows
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L:ℝ):Prop where
  hdet:IsUnit (gC y).det
  sy:∀i j,gC y i j=gC y j i
  pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (gC y) v
  slots:∀i j,|(‖y‖^2 • gC y) i j|≤2
  inv:∀i j,|((‖y‖^2 • gC y)⁻¹) i j|≤2
  priced:ActualOuterErnstFourRealPrices Er Φ β L y
  lower:‖y‖/2≤Λ y
  upper:Λ y≤L*‖y‖
  lapse:Λ y≤S.n
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (gC y) (Λ y) S.n X L ‖y‖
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
  maxwell:let d:=fun f=>actualNativeFrameD gC f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=(-S.n) • S.E₁+cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:TV y=(actualSpinFrame (gC y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:ZV y=(actualSpinFrame (gC y)).mulVec (cross3 X S.c)

structure PhysicalPotGradOriginalRows
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L μ:ℝ):Prop where
  hdet:IsUnit (gC y).det
  sy:∀i j,gC y i j=gC y j i
  pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (gC y) v
  slots:∀i j,|(‖μ⁻¹ • y‖^2 • gC y) i j|≤2
  inv:∀i j,|((‖μ⁻¹ • y‖^2 • gC y)⁻¹) i j|≤2
  priced:ActualOuterErnstFourRealPrices (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β L (μ⁻¹ • y)
  lower:‖μ⁻¹ • y‖/2≤Λ y
  upper:Λ y≤L*‖μ⁻¹ • y‖
  lapse:Λ y≤S.n
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (gC y) (Λ y) S.n X L ‖μ⁻¹ • y‖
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
  maxwell:let d:=fun f=>actualNativeFrameD gC f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=(-S.n) • S.E₁+cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:TV y=(actualSpinFrame (gC y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:ZV y=(actualSpinFrame (gC y)).mulVec (cross3 X S.c)


theorem physical_potgrad_commutes_with_local_mass_units
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (x:SpaceModel) (L μ:ℝ) (mp:0<μ)
    (J:PhysicalPotGradOriginalRows gC TV ZV Er Φ β Λ S E X (μ • x) L μ):
    PhysicalPotGradLocalRows (fun z=>gC (μ • z))
      (fun z=>μ • TV (μ • z)) (fun z=>μ • ZV (μ • z)) (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β
      (fun z=>Λ (μ • z)) (actualSpinTheOldPairInOriginalMassUnits μ S) (μ • E) X x L:=by
  have xx:μ⁻¹ • μ • x=x:=by rw [smul_smul,inv_mul_cancel₀ mp.ne',one_smul]
  have deriv:HasFDerivAt (fun z:SpaceModel=>μ • z) (μ • ContinuousLinearMap.id ℝ SpaceModel) x:=(hasFDerivAt_id (𝕜:=ℝ) x).const_smul μ
  let Q:=actualSpinTheOldPairInOriginalMassUnits μ S
  let P:=fun y=>(actualWeakErnstP Er y).re
  let b:=fun y=> -(actualWeakErnstP Er y).im
  let a:=fun y=>(actualWeakErnstC Er Φ y).re
  let j:=fun y=>(actualWeakErnstC Er Φ y).im
  let d:=fun f=>actualNativeFrameD gC f (μ • x)
  have cov (f:SpaceModel→ℝ) (df:DifferentiableAt ℝ f (μ • x)):
      actualNativeFrameD (fun z=>gC (μ • z)) (fun z=>f (μ • z)) x=μ • d f:=
    actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad gC f μ x df
  have cx (u:V3):cross3 X (μ • u)=μ • cross3 X u:=by
    ext i;fin_cases i <;> simp [cross3] <;> ring
  obtain ⟨_,_,_,es,zs,_⟩:=actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields S E X (b (μ • x)) μ
  refine ⟨J.hdet,J.sy,J.pos,by simpa only [xx] using J.slots,by simpa only [xx] using J.inv,by simpa only [xx] using J.priced,by simpa only [xx] using J.lower,by simpa only [xx] using J.upper,J.lapse,by change ActualOriginalWeakGraphForSharpSpinRimAt (gC (μ • x)) (Λ (μ • x)) S.n X L ‖x‖;simpa only [xx] using J.graph,J.re,J.first,J.second,?_,J.ljet.comp x deriv.differentiableAt,J.pjet.comp x deriv.differentiableAt,J.bjet.comp x deriv.differentiableAt,J.ajet.comp x deriv.differentiableAt,J.jjet.comp x deriv.differentiableAt,J.shift,?_,?_,?_⟩
  · exact J.square.comp_tendsto deriv.continuousAt.tendsto
  · have four:=J.maxwell
    change d P=S.n • E-cross3 X S.magnetic ∧ d b=(-S.n) • S.magnetic-cross3 X E ∧ d a=(-S.n) • S.E₁+cross3 X S.B₁ ∧ d j=(-S.n) • S.B₁-cross3 X S.E₁ at four
    let D:=fun f:SpaceModel→ℝ=>actualNativeFrameD (fun z=>gC (μ • z)) (fun z=>f (μ • z)) x
    change D P=S.n • μ • E-cross3 X (μ • S.magnetic) ∧ D b=(-S.n) • μ • S.magnetic-cross3 X (μ • E) ∧ D a=(-S.n) • μ • S.E₁+cross3 X (μ • S.B₁) ∧ D j=(-S.n) • μ • S.B₁-cross3 X (μ • S.E₁)
    dsimp only [D]
    rw [cov P J.pjet,cov b J.bjet,cov a J.ajet,cov j J.jjet,four.1,four.2.1,four.2.2.1,four.2.2.2]
    simp only [cx,smul_sub,smul_add,smul_comm μ S.n,smul_comm μ (-S.n),and_self]
  · change μ • TV (μ • x)=(actualSpinFrame (gC (μ • x))).mulVec (EStar Q (μ • E) (b (μ • x)))
    rw [es,Matrix.mulVec_smul,J.Ereal]
  · change μ • ZV (μ • x)=(actualSpinFrame (gC (μ • x))).mulVec (cross3 X Q.c)
    rw [zs,Matrix.mulVec_smul,J.Zreal]

theorem physical_potgrad_normalized_arrays_pay_test_current
    {Z₀:Type*} {f:Filter Z₀} (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,PhysicalPotGradLocalRows gC TV ZV Er Φ β Λ (S x) (E x) (X x) (y x) L)
    (v w:Z₀→ℝ) (ν:Z₀→V3)
    (vp:Tendsto (fun x=>(v x)^2-Λ (y x)) f (𝓝 0)) (wp:Tendsto (fun x=>(w x)^2) f (𝓝 0))
    (un:∀ᶠx in f,sq3 (ν x)=1):
    (∀ᶠx in f,(S x).t*((v x)^2+(w x)^2)≤(v x)^2-(w x)^2) ∧
    Tendsto (fun x=>testCurrent (S x) (E x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x)-
      (2:ℝ) • actualNativeFrameD gC Λ (y x)) f (𝓝 0) := by
  let r:=fun x=>‖y x‖
  let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
  let η:=fun x=>40*L^2*q x/r x
  let P:=fun z=>(actualWeakErnstP Er z).re
  let b:=fun z=> -(actualWeakErnstP Er z).im
  let a:=fun z=>(actualWeakErnstC Er Φ z).re
  let j:=fun z=>(actualWeakErnstC Er Φ z).im
  let d:=fun F x=>actualNativeFrameD gC F (y x)
  have L0:0≤L:=zero_le_one.trans Lp
  have lap:∀ᶠx in f,0≤Λ (y x) ∧ Λ (y x)≤L*r x:=src.mono (fun x h=>⟨(div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans h.lower,h.upper⟩)
  obtain ⟨budget,etaL,smallFlux⟩:=actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error r (fun x=>Λ (y x)) L Lp far lap
  have lf:Tendsto (fun x=>Λ (y x)) f atTop:=by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [far.eventually_ge_atTop (2*u),src] with x hr c;linarith only [hr,c.lower]
  have reg:∀ᶠx in f,PhysicalPotGradSmallTiltAt (S x) (E x) (X x) (d Λ x) (d P x) (d b x) (d a x) (d j x) (Λ (y x)) (b (y x)) (η x) (18*L):=by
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
  have out:=physical_potgrad_gives_the_two_switched_outer_fluxes S E X (d Λ) (d P) (d b) (d a) (d j) ν
    (fun x=>Λ (y x)) (fun x=>b (y x)) η v w (18*L) (by linarith only [Lp]) lf smallFlux reg vp wp un
  exact ⟨out.1,out.2.1⟩

theorem physical_potgrad_at_arbitrary_ADM_mass_gives_the_two_paper_scalar_flux_limits
    {V:Type*}{f:Filter V} (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ)
    (Λ:SpaceModel→ℝ) (S:V→ActualPairSlot) (ef X:V→V3) (y:V→SpaceModel) (L μ:ℝ) (Lp:1≤L) (μp:0<μ)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (old:∀ᶠx in f,PhysicalPotGradOriginalRows
      gC TV ZV Er Φ β Λ (S x) (ef x) (X x) (y x) L μ)
    (v w:V→ℝ)(ν:V→V3)
    (vp:Tendsto (fun x=>(v x)^2-Λ (y x)) f (𝓝 0)) (wp:Tendsto (fun x=>(w x)^2) f (𝓝 0))
    (un:∀ᶠx in f,sq3 (ν x)=1):
    (∀ᶠx in f,(S x).t*((v x)^2+(w x)^2)≤(v x)^2-(w x)^2) ∧
    Tendsto (fun x=>testCurrent (S x) (ef x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x)-
      (2:ℝ) • actualNativeFrameD gC Λ (y x)) f (𝓝 0) ∧
    Tendsto (fun x=>dot3 (ν x) (testCurrent (S x) (ef x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x))-
      2*dot3 (ν x) (actualNativeFrameD gC Λ (y x))) f (𝓝 0) := by
  let x:=fun j=>μ⁻¹ • y j
  have xy (j:V):μ • x j=y j:=by simp only [x,smul_smul,mul_inv_cancel₀ μp.ne',one_smul]
  have scale:Tendsto (fun j=>‖x j‖) f atTop:=by
    refine tendsto_atTop.mpr (fun a=>?_ )
    filter_upwards [far.eventually_ge_atTop (a*μ)] with j hj
    simpa only [x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr μp),inv_mul_eq_div,le_div_iff₀ μp] using hj
  let S':=fun j=>actualSpinTheOldPairInOriginalMassUnits μ (S j)
  let g:=fun z=>gC (μ • z)
  let ht:=fun z=>Λ (μ • z)
  let Er':=fun z=>Er (μ • z)
  let Φ':=fun z=>Φ (μ • z)
  have raw:∀ᶠj in f,PhysicalPotGradLocalRows g (fun z=>μ • TV (μ • z)) (fun z=>μ • ZV (μ • z))
      Er' Φ' β ht (S' j) (μ • ef j) (X j) (x j) L:=by
    filter_upwards [old] with j hj
    exact physical_potgrad_commutes_with_local_mass_units gC TV ZV Er Φ β Λ (S j) (ef j) (X j) (x j) L μ μp (by rw [xy];exact hj)
  have vp':Tendsto (fun j=>(v j)^2-ht (x j)) f (𝓝 0):=by simpa only [ht,xy] using vp
  obtain ⟨split,lim⟩:=physical_potgrad_normalized_arrays_pay_test_current g _ _ Er' Φ' β ht S'
    (fun j=>μ • ef j) X x L Lp scale raw v w ν vp' wp un
  have egrad:∀ᶠj in f,actualNativeFrameD g ht (x j)=μ • actualNativeFrameD gC Λ (y j):=by
    filter_upwards [old] with j hj
    have dg:DifferentiableAt ℝ Λ (μ • x j):=by rw [xy];exact hj.ljet
    simpa only [g,ht,xy] using actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad gC Λ μ (x j) dg
  have Eqt (j:V):actualWeakErnstP Er' (x j)=actualWeakErnstP Er (y j):=by simp only [actualWeakErnstP,actualWeakErnstU,Er',xy]
  have unscaled:Tendsto (fun j=>testCurrent (S j) (ef j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j)-
      (2:ℝ) • actualNativeFrameD gC Λ (y j)) f (𝓝 0) := by
    have H:=lim.const_smul μ⁻¹
    rw [smul_zero] at H
    apply H.congr'
    filter_upwards [egrad] with j d
    dsimp only [S']
    rw [Eqt,d,original_current_under_mass_units,smul_comm (2:ℝ) μ,←smul_sub,smul_smul,inv_mul_cancel₀ μp.ne',one_smul]
  have norm:∀ᶠj in f,sq3 (ν j)≤(1:ℝ)^2:=un.mono (fun j h=>by rw [h];norm_num)
  have contract:=actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero ν _ 1 zero_le_one norm unscaled
  refine ⟨split,unscaled,contract.congr (fun j=>?_)⟩
  simp [dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms physical_potgrad_at_arbitrary_ADM_mass_gives_the_two_paper_scalar_flux_limits
end
end EMClassification.Tod3.C30RSeatFlux
