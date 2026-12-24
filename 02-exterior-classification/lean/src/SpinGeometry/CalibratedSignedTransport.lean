import C30RSeatSpin.OriginalADMRayDrift

/-! For the physical logarithmic clock of the original metric, a single
O(1/r) signed coframe error on the exterior yields a uniform integrateable
absolute radial error on every ray, hence a finite multiplicative transport
price. The actual marked coefficient can be supplied by the same
chosen-geometry construction. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem original_logarithmic_lapse_and_uniform_field_difference_give_all_signed_radial_transport_tails
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<O.sameADMMass)
    (E:ℝ→SpaceModel→ℝ)
    (data:∃R≥1,∃B≥0,∀y:SpaceModel,R≤‖y‖→∀σ:ℝ,|σ|≤1→
      |E σ y - fderiv ℝ (Real.log ∘ trueOuterErnstLapse H τ O) y y|≤B/‖y‖):
    let e:=fun (σ:ℝ) (a:GraphUnitSphere) (t:ℝ)=>E σ (actualSpinPolarLog (a,t))
    ∃s₀≥0,∃K≥0,∀(σ:ℝ),|σ|≤1→∀(a:GraphUnitSphere)(s:ℝ),s₀≤s→
      (∀t≥s,|e σ a t-1|≤K*((1+t)/Real.exp t)) ∧
      (ContinuousOn (e σ a) (Ici s)→IntegrableOn (fun t=>e σ a t-1) (Ici s) ∧
        (∫t in Ici s,|e σ a t-1|)≤4*K*Real.exp (-s/2)):=by
  intro e
  obtain ⟨R,rr,B,bp,h⟩:=data
  have rp:0<R:=zero_lt_one.trans_le rr
  obtain ⟨s₁,sn,C,cp,raw⟩:=original_positive_ADM_gives_the_integrable_logarithmic_radial_drift_on_every_true_ray H τ O mp
  let s₀:=max s₁ (Real.log R)
  let K:=B+C
  have s0:0≤s₀:=sn.trans (le_max_left _ _)
  have kp:0≤K:=add_nonneg bp cp
  refine ⟨s₀,s0,K,kp,?_⟩
  intro σ sg a s hs
  have price (t:ℝ) (ht:s≤t):|e σ a t-1|≤K*((1+t)/Real.exp t):=by
    let y:=actualSpinPolarLog (a,t)
    let q:=fderiv ℝ (Real.log ∘ trueOuterErnstLapse H τ O) y y
    have yr:‖y‖=Real.exp t:=actual_spinPolarLog_radius _
    have inside:R≤‖y‖:=by
      rw [yr,←Real.exp_log rp];exact Real.exp_le_exp.mpr ((le_max_right _ _).trans (hs.trans ht))
    have tpos:0≤t:=s0.trans (hs.trans ht)
    have d:=h y inside σ sg
    rw [yr] at d
    have l:=((raw a s ((le_max_left _ _).trans hs)).1 t ht).2
    change |q-1|≤C*((1+t)/Real.exp t) at l
    have x:B/Real.exp t≤B*((1+t)/Real.exp t):=by
      rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg bp tpos]) (Real.exp_pos t).le
    calc _=|(e σ a t-q)+(q-1)|:=by congr 1;ring
         _≤|e σ a t-q|+|q-1|:=abs_add_le _ _
         _≤_ := (add_le_add (d.trans x) l).trans_eq (by unfold K;ring)
  refine ⟨price,?_⟩
  intro c
  let ext:=fun t=>e σ a (max s t)
  have regular:Continuous ext:=c.comp_continuous (continuous_const.max continuous_id) (fun u=>show s≤max s u from le_max_left s u)
  obtain ⟨i,b⟩:=actual_log_cylinder_signed_error_has_uniform_integral ext regular s K (s0.trans hs) kp (by
    intro t ht;simpa only [ext,max_eq_right ht,Real.log_exp] using price t ht)
  have eq:EqOn (fun t=>ext t-1) (fun t=>e σ a t-1) (Ici s):=fun t ht=>by simp only [ext,max_eq_right (show s≤t from ht)]
  refine ⟨i.congr_fun eq measurableSet_Ici,?_⟩
  calc (∫t in Ici s,|e σ a t-1|)=(∫t in Ici s,|ext t-1|):=setIntegral_congr_fun measurableSet_Ici (fun t ht=>congrArg abs (eq ht).symm)
       _≤_:=b

#print axioms original_logarithmic_lapse_and_uniform_field_difference_give_all_signed_radial_transport_tails
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin