import integration_tod3.RestActualHarmonicAdaptedTube
import integration_tod3.RestActualTwistCriticalAssembly

/-! The mixed coefficients of the very same harmonic metric pay their
part of the original graph weight. The only remaining graph budget is
the manuscript's O_3(1) height, whose first two ordinary derivatives
suffice to construct the genuine lapse-flux input. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem rest_mass_actual_tail_ratio_two_first_jet_prices
    (f b df db A r : ℝ) (R : 1≤r) (A0 : 0≤A)
    (F : 1/2≤f) (B : |b|≤A/r) (DF : |df|≤A/r^2) (DB : |db|≤A/r^2) :
    |b/f|≤(2*A)/r ∧ |db/f-b*df/f^2|≤(2*A+4*A^2)/r^2 := by
  have r0 : 0<r := zero_lt_one.trans_le R
  have f0 : 0<f := (by norm_num : (0:ℝ)<1/2).trans_le F
  have v : |b/f|≤(2*A)/r := by
    rw [abs_div,abs_of_pos f0]
    apply (div_le_iff₀ f0).2
    have E := mul_le_mul_of_nonneg_left F (show 0≤2*A/r by positivity)
    exact B.trans ((show A/r=(2*A/r)*(1/2) by ring).trans_le E)
  have d₁ : |db/f|≤(2*A)/r^2 := by
    rw [abs_div,abs_of_pos f0]
    apply (div_le_iff₀ f0).2
    have E := mul_le_mul_of_nonneg_left F (show 0≤2*A/r^2 by positivity)
    exact DB.trans ((show A/r^2=(2*A/r^2)*(1/2) by ring).trans_le E)
  have d₂ : |b*df/f^2|≤(4*A^2)/r^2 := by
    have B₁ : |b|≤A := B.trans ((div_le_iff₀ r0).2 (by nlinarith only [mul_le_mul_of_nonneg_left R A0]))
    simp only [abs_div,abs_mul,abs_of_nonneg (sq_nonneg f)]
    apply (div_le_iff₀ (sq_pos_of_pos f0)).2
    have E := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show (0:ℝ)≤1/2 by norm_num) F 2)
      (show 0≤4*A^2/r^2 by positivity)
    exact (mul_le_mul B₁ DF (abs_nonneg _) A0).trans
      ((show A*(A/r^2)=(4*A^2/r^2)*(1/2)^2 by ring).trans_le E)
  exact ⟨v,((abs_sub ..).trans (add_le_add d₁ d₂)).trans_eq (by ring)⟩

theorem rest_mass_actual_same_harmonic_shift_has_true_first_jet_price
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    let w := fun i : Ix3=>fun x=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) i
    ∃ R K : ℝ,1≤R ∧ 0≤K ∧ ∀ x : SpaceModel,R<‖x‖ → ∀ i,
      DifferentiableAt ℝ (w i) x ∧ |w i x|≤K/‖x‖ ∧
        ∀ a : Ix3,|normCutSpatialPartial (w i) x a|≤K/‖x‖^2 := by
  let w := fun i : Ix3=>fun x=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) i
  let f := restMassSameWrittenF C τ
  let k := fun i : Ix3=>C.state τ (.inl (0,i.succ))
  let b := fun i : Ix3=>fun y : SpaceModel=> -k i y
  obtain ⟨A,A0,J⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  let R := max S (max (max (2*L.radius) 1) (2*A+1))
  let K := 2*A+4*A^2
  have R₀ : 1≤R := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨R,K,R₀,by unfold K; positivity,?_⟩
  intro x hx i
  let r := ‖x‖
  have r1 : 1≤r := R₀.trans hx.le
  have r0 : 0<r := zero_lt_one.trans_le r1
  have hV : restTimeWrittenSlice τ x∈V := tail x ((le_max_left _ _).trans_lt hx)
  have t : max (2*L.radius) 1<r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
  have JR := J x t
  have A2 : 2*A+1<r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
  have FA : |C.state τ (.inl (0,0)) x|≤1/2 := (JR _).1.trans ((div_le_iff₀ r0).2 (by linarith only [A2]))
  have F : 1/2≤f x := by
    change 1/2≤1-C.state τ (.inl (0,0)) x
    linarith only [(le_abs_self _).trans FA]
  have f0 : f x≠0 := (show 0<f x from (by norm_num : (0:ℝ)<1/2).trans_le F).ne'
  have fe : w i=fun y=>b i y/f y := by
    funext y
    unfold w b k restActualPhysicalOrbitShift
    rw [←rest_mass_same_written_f_is_Killing_norm]
    change -C.metric (restTimeWrittenSlice τ y) 0 i.succ/f y=
      -(C.metric (restTimeWrittenSlice τ y) 0 i.succ-originalRestFlatMetric 0 i.succ)/f y
    rw [(rest_actual_flat_time0_and_mixed i).2,sub_zero]
  have KD : DifferentiableAt ℝ (k i) x := by
    let U := (restTimeWrittenSlice τ) ⁻¹' V
    have Uo := C.isOpen.preimage (rest_true_time_slice_continuous τ)
    have z := rest_original_stationary_state_smooth C τ (.inl (0,i.succ)) U (fun _ h=>h)
    exact ((z x hV).contDiffAt (Uo.mem_nhds hV)).differentiableAt (by simp)
  have bD : DifferentiableAt ℝ (b i) x := KD.neg
  obtain ⟨fD,f'⟩ := rest_mass_same_written_f_and_first_derivative C τ x hV
  have wD : DifferentiableAt ℝ (w i) x := by
    rw [fe]
    simp only [div_eq_mul_inv]
    exact bD.mul ((differentiableAt_inv f0).comp x fD)
  have b₀ : |b i x|≤A/r := by
    simpa only [b,k,abs_neg] using (JR (.inl (0,i.succ))).1
  have f₁ (a : Ix3) : |normCutSpatialPartial f x a|≤A/r^2 := by
    rw [f' a,abs_neg]
    exact (JR (.inl (0,0))).2 a
  have b₁ (a : Ix3) : |normCutSpatialPartial (b i) x a|≤A/r^2 := by
    change |(fderiv ℝ (-(k i)) x) (endUnitAxis a)|≤_
    rw [KD.hasFDerivAt.neg.fderiv,_root_.neg_apply,abs_neg]
    exact (JR (.inl (0,i.succ))).2 a
  have Q (a : Ix3) := rest_mass_actual_tail_ratio_two_first_jet_prices
    (f x) (b i x) (normCutSpatialPartial f x a) (normCutSpatialPartial (b i) x a)
      A r r1 A0 F b₀ (f₁ a) (b₁ a)
  refine ⟨wD,?_,?_⟩
  · change |w i x|≤_
    rw [congrFun fe x]
    exact (Q 0).1.trans (div_le_div_of_nonneg_right (by unfold K; nlinarith only [sq_nonneg A]) r0.le)
  · intro a
    let q := normCutLine x (endUnitAxis a)
    have q0 : q 0=x := by simp [q,normCutLine]
    have D₁ : HasDerivAt (fun t=>b i (q t)) (normCutSpatialPartial (b i) x a) 0 :=
      norm_cut_line_derivative (b i) (A:=endUnitAxis a) bD
    have D₂ : HasDerivAt (fun t=>f (q t)) (normCutSpatialPartial f x a) 0 :=
      norm_cut_line_derivative f (A:=endUnitAxis a) fD
    have D₃ : HasDerivAt (fun t=>w i (q t)) (normCutSpatialPartial (w i) x a) 0 :=
      norm_cut_line_derivative (w i) (A:=endUnitAxis a) wD
    have E : (fun t=>w i (q t))=(fun t=>b i (q t)/f (q t)) := by
      funext t
      exact congrFun fe (q t)
    rw [E] at D₃
    have V := D₃.unique (D₁.div D₂ (by rw [q0]; exact f0))
    change normCutSpatialPartial (w i) x a=
      (normCutSpatialPartial (b i) x a*f (q 0)-b i (q 0)*normCutSpatialPartial f x a)/(f (q 0))^2 at V
    rw [q0] at V
    have Z : normCutSpatialPartial (w i) x a=
        normCutSpatialPartial (b i) x a/f x-b i x*normCutSpatialPartial f x a/(f x)^2 := by
      rw [V]
      field_simp [f0]
    change |normCutSpatialPartial (w i) x a|≤_
    rw [Z]
    exact (Q a).2

theorem rest_mass_actual_graph_height_first_two_prices_supply_same_shift
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (v : SpaceModel→ℝ) (T : ℝ) (vS : ContDiffOn ℝ ∞ v (restActualExteriorOpen T))
    (A : ℝ) (A0 : 0≤A)
    (Vh : ∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤A/‖x‖ ∧
        ∀ a : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x a|≤A/‖x‖^2) :
    ∃ R K : ℝ,1≤R ∧ T≤R ∧ 0≤K ∧ ∀ x : SpaceModel,R<‖x‖ → ∀ i : Ix3,
      |restMassSamePhysicalGraphShift C τ v x i|≤K/‖x‖ ∧
        ∀ a : Ix3,|normCutSpatialPartial (fun y=>restMassSamePhysicalGraphShift C τ v y i) x a|≤K/‖x‖^2 := by
  obtain ⟨R,K,R1,K0,Θ⟩ := rest_mass_actual_same_harmonic_shift_has_true_first_jet_price L tail
  let U := restActualExteriorOpen T
  have Uo := rest_actual_exterior_isOpen T
  have D := vS.fderiv_of_isOpen Uo (by simp : ∞+1≤∞)
  refine ⟨max T R,A+K,R1.trans (le_max_right _ _),le_max_left _ _,add_nonneg A0 K0,?_⟩
  intro x hx i
  have t : T<‖x‖ := (le_max_left _ _).trans_lt hx
  have r : R<‖x‖ := (le_max_right _ _).trans_lt hx
  let d := fun y=>normCutSpatialPartial v y i
  let θ := fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y) i
  have DC : ContDiffOn ℝ ∞ d U := D.clm_apply contDiffOn_const
  have dD := ((DC x t).contDiffAt (Uo.mem_nhds t)).differentiableAt (by simp)
  have θD : DifferentiableAt ℝ θ x := (Θ x r i).1
  have V := Vh x t i
  have W := Θ x r i
  refine ⟨?_,?_⟩
  · change |d x+θ x|≤_
    exact ((abs_add_le ..).trans (add_le_add V.1 W.2.1)).trans_eq (by rw [add_div])
  · intro a
    change |normCutSpatialPartial (fun y=>d y+θ y) x a|≤_
    have E : normCutSpatialPartial (fun y=>d y+θ y) x a=
        normCutSpatialPartial d x a+normCutSpatialPartial θ x a := by
      change (fderiv ℝ (d+θ) x) (endUnitAxis a)=_
      rw [(dD.hasFDerivAt.add θD.hasFDerivAt).fderiv,_root_.add_apply]
      rfl
    rw [E]
    exact ((abs_add_le ..).trans (add_le_add (V.2 a) (W.2.2 a))).trans_eq (by rw [add_div])

#print axioms rest_mass_actual_tail_ratio_two_first_jet_prices
#print axioms rest_mass_actual_same_harmonic_shift_has_true_first_jet_price
#print axioms rest_mass_actual_graph_height_first_two_prices_supply_same_shift
end
end EMClassification.Tod3.RestHarmonic
