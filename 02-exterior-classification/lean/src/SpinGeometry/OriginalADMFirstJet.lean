import C30RSeatSpin.LapseLocalJet
import C30RSeatSpin.LapseFirstPrice
import integration_tod3.SpinActualOneBareOriginalInputControlsTheFourRealReciprocalErnstAndMaxwellRatiosAndTheirEntireFirstJetsInEveryDirectionAtItsTrueMassAndPhase

/-! A first-jet estimate for the positive lapse itself, for the native
unscaled physical receipt. In mass coordinates x↦μx the gradient has the
unit radial leading vector with an integrable logarithmic error. There is
no lapse, derivative, spinor, Maxwell-energy sign, or graph estimate as
input to this statement. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux RestNewton StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem original_positive_ADM_mass_fixes_the_entire_first_jet_of_its_true_lapse
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) :
    let Q:=fun x:SpaceModel=>trueOuterErnstLapse H τ O (O.sameADMMass • x)
    ∃R≥1,∃K≥0,∀x:SpaceModel,R<‖x‖→
      |Q x-‖x‖|≤K*(1+Real.log ‖x‖) ∧
      ∀i:Ix3,|graphDir (endUnitAxis i) Q x - x i/‖x‖|≤K*(1+Real.log ‖x‖)/‖x‖ := by
  intro Q
  let μ:=O.sameADMMass
  let C:=O.A.toPhysicalChart
  let φ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
  let E:=fun y=>C.ernst φ (restTimeWrittenSlice τ y)
  let F:=fun y=>C.complexPotential (restTimeWrittenSlice τ y)
  let E₁:=fun x:SpaceModel=>E (μ • x)
  let F₁:=fun x:SpaceModel=>F (μ • x)
  let β:=((O.critical.coefficient (.inr false):ℂ)+Complex.I*(O.critical.coefficient (.inr true):ℂ))/(μ:ℂ)
  obtain ⟨T,t1,A,A1,rows'⟩:=actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly H τ O mp 1 (by simp)
  have rows (x:SpaceModel) (h:T<‖x‖) : ActualOuterErnstFourRealPrices E₁ F₁ β A x := by
    simpa only [one_mul] using rows' x h
  obtain ⟨R₀,_,lp⟩:=original_nonzero_positive_ernst_tail H τ O mp
  obtain ⟨R₁,_,B,_,complex⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ O
  have hlim:=rest_actual_log_over_radius_zero.const_mul A
  rw [mul_zero] at hlim
  obtain ⟨L,small⟩:=eventually_atTop.mp (hlim.eventually_le_const (by norm_num : (0:ℝ)<1/4))
  let rStar:=max (max T (max R₀ R₁/μ)) (max 4 L)
  have rT:T≤rStar:=(le_max_left _ _).trans (le_max_left _ _)
  have rμ:(max R₀ R₁)/μ≤rStar:=(le_max_right _ _).trans (le_max_left _ _)
  have r4:4≤rStar:=(le_max_left _ _).trans (le_max_right _ _)
  have rL:L≤rStar:=(le_max_right _ _).trans (le_max_right _ _)
  have rbig (x:SpaceModel) (hx:rStar<‖x‖) : max R₀ R₁<‖μ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg mp.le,mul_comm μ]
    exact (div_lt_iff₀ mp).mp (rμ.trans_lt hx)
  let P:=fun x=>(actualWeakErnstP E₁ x).re
  let b:=fun x=> -(actualWeakErnstP E₁ x).im
  let a:=fun x=>(actualWeakErnstC E₁ F₁ x).re
  let j:=fun x=>(actualWeakErnstC E₁ F₁ x).im
  have pos (x:SpaceModel) (hx:rStar<‖x‖) := lp (μ • x) ((le_max_left _ _).trans (rbig x hx).le)
  have square (x:SpaceModel) (hx:rStar<‖x‖) :
      Q x^2=P x^2+b x^2+a x^2+j x^2-1 :=
    original_positive_lapse_is_the_same_four_reciprocal_norm H τ O (μ • x) (pos x hx).1
  have A0:0≤A:=zero_le_one.trans A1
  let K:=2*(4*A+3*A^2)
  have ck:3*A≤K:=by unfold K;nlinarith only [A0,sq_nonneg A]
  refine ⟨rStar,t1.trans rT,K,by dsimp only [K];positivity,?_⟩
  intro x hx
  let r:=‖x‖
  let l:=1+Real.log r
  have r1:1≤r:=(t1.trans rT).trans hx.le
  have rp:0<r:=zero_lt_one.trans_le r1
  have l1:1≤l:=by dsimp only [l];linarith only [Real.log_nonneg r1]
  have lr:l≤r:=by dsimp only [l];linarith only [Real.log_le_sub_one_of_pos rp]
  have raw:=rows x (rT.trans_lt hx)
  change |P x-r|≤A*l ∧ |b x|≤A*l ∧ |a x|≤A ∧ |j x|≤A ∧ _ at raw
  obtain ⟨pr,br,ar,jr,dr⟩:=raw
  have Al4:A*l≤r/4:=by
    have h:A*l/r≤1/4:=by simpa only [←mul_div_assoc] using small r (rL.trans hx.le)
    have h':=(div_le_iff₀ rp).mp h
    linarith only [h']
  have fourR:4≤r:=r4.trans hx.le
  have pmin:3*r/4≤P x:=by linarith only [(abs_le.mp pr).1,Al4]
  have pn:0≤P x:=by linarith only [pmin,rp]
  have qn:0≤Q x:=(pos x hx).1.le
  have qmin:r≤2*Q x:=by
    by_contra! smallQ
    have sep:0<(r/2-Q x)*(r/2+Q x):=mul_pos (by linarith only [smallQ]) (by linarith only [rp,qn])
    have pSq:0≤(P x-3*r/4)*(P x+3*r/4):=mul_nonneg (by linarith only [pmin]) (by linarith only [pn,rp])
    have rg:0≤(r-4)*(r+4):=mul_nonneg (by linarith only [fourR]) (by linarith only [rp])
    nlinarith only [square x hx,sep,pSq,rg,sq_nonneg (b x),sq_nonneg (a x),sq_nonneg (j x)]
  have dilation:DifferentiableAt ℝ (fun z:SpaceModel=>μ • z) x:=differentiableAt_id.const_smul μ
  have ED:DifferentiableAt ℝ E₁ x:=(complex (μ • x) ((le_max_right _ _).trans_lt (rbig x hx))).1.comp x dilation
  have FD:DifferentiableAt ℝ F₁ x:=(complex (μ • x) ((le_max_right _ _).trans_lt (rbig x hx))).2.1.comp x dilation
  have QD:DifferentiableAt ℝ Q x:=((pos x hx).2.differentiableAt (by simp)).comp x dilation
  have nz:actualWeakErnstU E₁ x≠0:=by
    have qpos:0<Real.sqrt (-C.metric (restTimeWrittenSlice τ (μ • x)) 0 0/Complex.normSq (actualWeakErnstU E₁ x)):=(pos x hx).1
    intro u
    rw [u,map_zero,div_zero,Real.sqrt_zero] at qpos
    exact (lt_irrefl _ qpos)
  obtain ⟨pd,bd,ad,jd⟩:=reciprocal_slots_are_differentiable_on_the_same_physical_germ E₁ F₁ x ED FD nz
  have germ:(fun y=>Q y^2)=ᶠ[𝓝 x] fun y=>P y^2+b y^2+a y^2+j y^2-1:=by
    have near:∀ᶠy in 𝓝 x,rStar<‖y‖:=(isOpen_lt continuous_const continuous_norm).mem_nhds hx
    exact near.mono (fun y hy=>square y hy)
  have bound (i:Ix3):
      |Q x-r|≤3*A*l ∧ |graphDir (endUnitAxis i) Q x-x i/r|≤K*l/r := by
    have c:|x i/r|≤1:=by
      rw [abs_div,abs_of_pos rp]
      exact (div_le_one rp).2 (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
    exact four_actual_scalar_prices_control_the_positive_radial_lapse_jet r l A (Q x) (P x) (b x) (a x) (j x)
      _ _ _ _ _ _ r1 l1 lr A1 (by linarith only [Al4,rp]) qn pn qmin (square x hx)
      (differentiate_original_lapse_norm Q P b a j x (endUnitAxis i) QD pd bd ad jd germ)
      pr br ar jr c (dr i).1 (dr i).2.1 (dr i).2.2.1 (dr i).2.2.2
  exact ⟨(bound 0).1.trans (mul_le_mul_of_nonneg_right ck (zero_le_one.trans l1)),fun i=>(bound i).2⟩

#print axioms original_positive_ADM_mass_fixes_the_entire_first_jet_of_its_true_lapse
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin