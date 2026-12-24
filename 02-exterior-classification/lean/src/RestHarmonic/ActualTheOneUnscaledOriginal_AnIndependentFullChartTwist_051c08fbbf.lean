import integration_tod3.RestActualOriginalReceiptMassUnits
import integration_tod3.RestActualQuantitativeErnstMassDilation
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestNewton Matrix
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9300000

theorem rest_mass_the_original_real_Ernst_first_row_only_needs_the_true_slice_metric_and_Maxwell_potentials_not_an_independent_normalized_twist_on_the_whole_chart
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (ψ₀ : SpaceTimeModel→ℝ)
    (tail : ∀ y : SpaceModel,S<‖y‖ → restTimeWrittenSlice τ y∈V) :
    let A := fun y=>C.ernst ψ₀ (restTimeWrittenSlice τ y)
    ∃ R K : ℝ,0≤K ∧ ∀ x : SpaceModel,R<‖x‖→∀ i : Ix3,
      |graphDir (endUnitAxis i) (fun y=>(A y).re) x-
        L.coefficient (.inl (0,0))*‖x‖^(-3:ℝ)*x i|≤K*((1+Real.log ‖x‖)/‖x‖^3) := by
  intro A
  let g := C.state τ (.inl (0,0))
  let a := C.state τ (.inr false)
  let b := C.state τ (.inr true)
  obtain ⟨K,K₀,P⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  let C₁ := |L.coefficient (.inr false)|+K
  let C₂ := |L.coefficient (.inr true)|+K
  have C₁₀ : 0≤C₁ := add_nonneg (abs_nonneg _) K₀
  have C₂₀ : 0≤C₂ := add_nonneg (abs_nonneg _) K₀
  refine ⟨max S (max (2*L.radius) 2),K+2*C₁^2+2*C₂^2,by positivity,?_⟩
  intro x hx i
  let r := ‖x‖
  let e := endUnitAxis i
  have r₁ : 1≤r := (by norm_num : (1:ℝ)≤2).trans
    ((le_trans (le_max_right (2*L.radius) 2) (le_max_right S _)).trans hx.le)
  have r₀ : 0<r := zero_lt_one.trans_le r₁
  have price (k : RestPhysicalComponent) := P x ((le_max_right _ _).trans_lt hx) k
  have z₀ : restTimeWrittenSlice τ x∈V := tail x ((le_max_left _ _).trans_lt hx)
  have vd (k : RestPhysicalComponent) : DifferentiableAt ℝ (C.state τ k) x := by
    let U := restTimeWrittenSlice τ ⁻¹' V
    have HO : IsOpen U := C.isOpen.preimage (continuous_iff_continuousAt.mpr fun y=>
      (rest_time_written_slice_hasFDerivAt τ y).continuousAt)
    have hs : ContDiffOn ℝ ∞ (C.state τ k) U :=
      rest_original_stationary_state_smooth C τ k U (fun _ h=>h)
    exact ((hs x z₀).contDiffAt (HO.mem_nhds z₀)).differentiableAt (by simp)
  have zB : |x i|≤r := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have A₁ := rest_actual_log_first_jet_implies_pure_first_bounds r (a x) (graphDir e a x) (x i)
    (L.coefficient (.inr false)) K r₁ K₀ zB (price (.inr false)).1 ((price (.inr false)).2 i)
  have A₂ := rest_actual_log_first_jet_implies_pure_first_bounds r (b x) (graphDir e b x) (x i)
    (L.coefficient (.inr true)) K r₁ K₀ zB (price (.inr true)).1 ((price (.inr true)).2 i)
  have Aeq : (fun v=>(A v).re)=(fun v=>(1-g v)-(a v)^2-(b v)^2) := by
    funext v
    unfold A RestActualStationaryChart.ernst
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    simp [g,a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
      originalRestFlatMetric,Matrix.diagonal_apply]
  have D := ((((vd (.inl (0,0))).hasFDerivAt.const_sub (1:ℝ)).sub
    ((vd (.inr false)).hasFDerivAt.pow 2)).sub ((vd (.inr true)).hasFDerivAt.pow 2)).fderiv
  have H : graphDir e (fun v=>(A v).re) x=
        -graphDir e g x-2*a x*graphDir e a x-2*b x*graphDir e b x := by
    unfold graphDir
    change fderiv ℝ (fun v=>1-g v-(a v)^2-(b v)^2) x=_ at D
    rw [Aeq,D]
    simp [g,a,b]
  rw [H,show -graphDir e g x-2*a x*graphDir e a x-2*b x*graphDir e b x-
      L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i=
      -(graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i)-
      2*a x*graphDir e a x-2*b x*graphDir e b x by ring]
  have scale (V : ℝ) (vp : 0≤V) : V/r^3≤V*((1+Real.log r)/r^3) := by
    rw [←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos r₀ 3)).mpr (by nlinarith only [mul_nonneg vp (Real.log_nonneg r₁)])
  have Z : 1/r^3≤(1+Real.log r)/r^3 :=
    (div_le_div_iff_of_pos_right (pow_pos r₀ 3)).mpr (by linarith only [Real.log_nonneg r₁])
  have c₁ : |2*a x*graphDir e a x|≤(2*C₁^2)*((1+Real.log r)/r^3) :=
    (rest_actual_quadratic_values_and_first_cost r C₁ (a x) (graphDir e a x) r₀ C₁₀ A₁.1 A₁.2).2.trans
      (scale (2*C₁^2) (by positivity))
  have c₂ : |2*b x*graphDir e b x|≤(2*C₂^2)*((1+Real.log r)/r^3) :=
    (rest_actual_quadratic_values_and_first_cost r C₂ (b x) (graphDir e b x) r₀ C₂₀ A₂.1 A₂.2).2.trans
      (scale (2*C₂^2) (by positivity))
  have F := abs_sub (-(graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i))
    (2*a x*graphDir e a x)
  rw [abs_neg] at F
  have T := (price (.inl (0,0))).2 i
  change |graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i|≤_ at T
  refine (abs_sub _ _).trans ?_
  linarith only [F,T,c₁,c₂]


theorem rest_mass_the_logarithmic_Ernst_and_Maxwell_critical_remainders_need_only_the_true_differential_and_normalized_value_on_the_actual_ADM_tail
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (φ : SpaceTimeModel→ℝ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (actualJet:∃T:ℝ,∀x:SpaceModel,T<‖x‖→let z:=restTimeWrittenSlice τ x
      DifferentiableAt ℝ φ z ∧ ∀i:Ix3,chartPartial φ z i.succ=restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation z i.succ)
    (value:∃T,∃G≥0,∀x:SpaceModel,T≤‖x‖→|φ (restTimeWrittenSlice τ x)|≤G*restActualTwistRadialPrimitive ‖x‖) :
    let E := fun x=>C.ernst φ (restTimeWrittenSlice τ x)
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let β := (L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ)
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖→
      DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ Φ x ∧
      restActualComplexCriticalFirstAt E Φ (L.coefficient (.inl (0,0))) β K x := by
  intro E Φ β
  obtain ⟨B,B₀,H⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  obtain ⟨A,A₀,HPure⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨R₀,D,D₀,HD⟩ := rest_mass_the_original_real_Ernst_first_row_only_needs_the_true_slice_metric_and_Maxwell_potentials_not_an_independent_normalized_twist_on_the_whole_chart L φ tail
  obtain ⟨R₁,R₁one,F,F₀,HF⟩ := rest_actual_same_end_corrected_twist_d_log L tail
  obtain ⟨T,JT⟩:=actualJet
  obtain ⟨U,G,G₀,HG₀⟩:=value
  let R₂:=max U T
  have HG (x:SpaceModel) (w:R₂≤‖x‖):|φ (restTimeWrittenSlice τ x)|≤G*restActualTwistRadialPrimitive ‖x‖:=HG₀ x ((le_max_left _ _).trans w)
  let R := max (max (2*L.radius) 2) (max S (max R₀ (max R₁ R₂)))
  let K := 2*B+2*A^2+D+F+G
  have Rmin : 1≤R := (show (1:ℝ)≤2 by norm_num).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨R,Rmin,K,by unfold K; positivity,?_⟩
  intro x hx
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let g := C.state τ (.inl (0,0))
  let a := C.state τ (.inr false)
  let b := C.state τ (.inr true)
  let ψ := fun y=>φ (restTimeWrittenSlice τ y)
  let m := L.coefficient (.inl (0,0))
  let e := L.coefficient (.inr false)
  let f := L.coefficient (.inr true)
  let p : ℝ := (1+Real.log r)/r^2
  let q : ℝ := (1+Real.log r)/r^3
  have rone : 1≤r := Rmin.trans hx.le
  have rpos : 0<r := zero_lt_one.trans_le rone
  have log0 : 0≤Real.log r := Real.log_nonneg rone
  have p0 : 0≤p := by unfold p; positivity
  have q0 : 0≤q := by unfold q; positivity
  have hxCommon : max (2*L.radius) 2<r := (le_max_left _ _).trans_lt hx
  have hxPure : max (2*L.radius) 1<r :=
    (max_le_max le_rfl (show (1:ℝ)≤2 by norm_num)).trans_lt hxCommon
  have hz : z∈V := tail x (((le_max_left S _).trans (le_max_right _ _)).trans_lt hx)
  have hv (k : RestPhysicalComponent) :
      |C.state τ k x-L.coefficient k*r⁻¹|≤B*p ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) (C.state τ k) x+L.coefficient k*r^(-3:ℝ)*x i|≤B*q :=
    H x hxCommon k
  have ha : |a x|≤A/r := (HPure x hxPure (.inr false)).1
  have hb : |b x|≤A/r := (HPure x hxPure (.inr true)).1
  have sq2 {c : ℝ} (h : |c|≤A/r) : |c^2|≤A^2*p := by
    have S := rest_actual_quadratic_values_and_first_cost r A c 0 rpos A₀ h (by simp; positivity)
    refine S.1.trans ?_
    unfold p
    rw [←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rpos)).mpr
      (by nlinarith only [mul_nonneg (sq_nonneg A) log0])
  have ψv : |ψ x|≤G*p := by
    have H := HG x (((((le_max_right R₁ R₂).trans (le_max_right R₀ _)).trans
      (le_max_right S _)).trans (le_max_right _ _)).trans hx.le)
    change |ψ x|≤G*restActualTwistRadialPrimitive r at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ G₀)
    unfold restActualTwistRadialPrimitive p
    have F : (2*Real.log r+3)/(4*r^2) = ((2*Real.log r+3)/4)/r^2 := by ring
    rw [F]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rpos)).mpr (by linarith only [log0])
  have zd (i j : Ix4) : DifferentiableAt ℝ (fun v=>C.metric v i j) z :=
    ((C.metricSmooth i j z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ad : DifferentiableAt ℝ C.electric z :=
    ((C.electricSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have bd : DifferentiableAt ℝ C.magnetic z :=
    ((C.magneticSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have late:R₂<r:=((((le_max_right R₁ R₂).trans (le_max_right R₀ _)).trans (le_max_right S _)).trans (le_max_right _ _)).trans_lt hx
  obtain ⟨pd0,JZ⟩:=JT x ((le_max_right U T).trans_lt late)
  have pd:DifferentiableAt ℝ φ z:=pd0
  let js := rest_time_written_slice_hasFDerivAt τ x
  have Ed : DifferentiableAt ℝ E x := by
    have I : DifferentiableAt ℝ (C.ernst φ) z := by
      unfold RestActualStationaryChart.ernst
      exact (Complex.ofRealCLM.differentiableAt.comp z (((zd 0 0).neg.sub (ad.pow 2)).sub (bd.pow 2))).add
        ((Complex.ofRealCLM.differentiableAt.comp z pd).const_mul Complex.I)
    exact I.comp x js.differentiableAt
  have Φd : DifferentiableAt ℝ Φ x := by
    have I : DifferentiableAt ℝ C.complexPotential z := by
      unfold RestActualStationaryChart.complexPotential
      exact (Complex.ofRealCLM.differentiableAt.comp z ad).add
        ((Complex.ofRealCLM.differentiableAt.comp z bd).const_mul Complex.I)
    exact I.comp x js.differentiableAt
  have Eeq : (fun y=>(E y).re)=(fun y=>1-g y-(a y)^2-(b y)^2) := by
    funext y
    unfold E RestActualStationaryChart.ernst
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    simp [g,a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
      originalRestFlatMetric,Matrix.diagonal_apply]
  have Qeq : (fun y=>(E y).im)=ψ := by
    funext y
    unfold E ψ RestActualStationaryChart.ernst
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,Complex.ofReal_re,zero_add]
  have Aeq : (fun y=>(Φ y).re)=a := by
    funext y
    simp [Φ,a,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  have Beq : (fun y=>(Φ y).im)=b := by
    funext y
    simp [Φ,b,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  have Er : |(E x).re-1+m/r|≤(B+2*A^2)*p := by
    rw [congrFun Eeq x,show 1-g x-(a x)^2-(b x)^2-1+m/r=
      -(g x-m*r⁻¹)-(a x)^2-(b x)^2 by rw [div_eq_mul_inv]; ring]
    have H := abs_sub (-(g x-m*r⁻¹)) ((a x)^2)
    rw [abs_neg] at H
    refine (abs_sub _ _).trans ?_
    nlinarith only [H,(hv (.inl (0,0))).1,sq2 ha,sq2 hb]
  have EK : (B+2*A^2)*p+G*p≤K*p := by
    unfold K
    nlinarith only [mul_nonneg B₀ p0,mul_nonneg D₀ p0,mul_nonneg F₀ p0]
  have FK : B*p+B*p≤K*p := by
    unfold K
    nlinarith only [mul_nonneg A₀ p0,mul_nonneg (sq_nonneg A) p0,
      mul_nonneg D₀ p0,mul_nonneg F₀ p0,mul_nonneg G₀ p0]
  refine ⟨Ed,Φd,?_⟩
  change ‖E x-1+(m/r:ℝ)‖≤K*p ∧ ‖Φ x-β/(r:ℂ)‖≤K*p ∧ _
  refine ⟨?_,?_,?_⟩
  · refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans EK
    · simpa only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] using Er
    · simpa only [Complex.add_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im,
        sub_zero,add_zero,congrFun Qeq x] using ψv
  · have βr : (β/(r:ℂ)).re=e*r⁻¹ := by
      rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      simp [β,e]
    have βi : (β/(r:ℂ)).im=f*r⁻¹ := by
      rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add]
      simp [β,f]
    refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans FK
    · simpa only [Complex.sub_re,βr,congrFun Aeq x] using (hv (.inr false)).1
    · simpa only [Complex.sub_im,βi,congrFun Beq x] using (hv (.inr true)).1
  · intro i
    let v := endUnitAxis i
    have de := SwitchedFlux.actual_outer_complex_written_direction_projects E x v Ed
    have dΦ := SwitchedFlux.actual_outer_complex_written_direction_projects Φ x v Φd
    have dt : |graphDir v ψ x|≤F*q := by
      unfold v ψ
      rw [rest_actual_on_same_slice_spatial_derivative _ τ x pd i,JZ i]
      exact HF x (((((le_max_left R₁ R₂).trans (le_max_right R₀ _)).trans
        (le_max_right S _)).trans (le_max_right _ _)).trans_lt hx) i
    have Dp : |graphDir v (fun y=>(E y).re) x-m*r^(-3:ℝ)*x i|≤D*q :=
      HD x ((((le_max_left R₀ _).trans (le_max_right S _)).trans (le_max_right _ _)).trans_lt hx) i
    have EK' : D*q+F*q≤K*q := by
      unfold K
      nlinarith only [mul_nonneg B₀ q0,mul_nonneg (sq_nonneg A) q0,mul_nonneg G₀ q0]
    have FK' : B*q+B*q≤K*q := by
      unfold K
      nlinarith only [mul_nonneg (sq_nonneg A) q0,mul_nonneg D₀ q0,mul_nonneg F₀ q0,mul_nonneg G₀ q0]
    change ‖(fderiv ℝ E x) v-(m*r^(-3:ℝ)*x i:ℝ)‖≤K*q ∧
      ‖(fderiv ℝ Φ x) v+β*(r^(-3:ℝ)*x i:ℝ)‖≤K*q
    constructor
    · refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans EK'
      · simpa only [Complex.sub_re,Complex.ofReal_re,de.1] using Dp
      · simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,de.2,Qeq] using dt
    · have br : β.re=e := by simp [β,e]
      have bi : β.im=f := by simp [β,f]
      have βr : (β*(r^(-3:ℝ)*x i:ℝ)).re=e*r^(-3:ℝ)*x i := by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,br,mul_assoc]
      have βi : (β*(r^(-3:ℝ)*x i:ℝ)).im=f*r^(-3:ℝ)*x i := by
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,bi,mul_assoc]
      refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans FK'
      · simpa only [Complex.add_re,βr,dΦ.1,Aeq] using (hv (.inr false)).2 i
      · simpa only [Complex.add_im,βi,dΦ.2,Beq] using (hv (.inr true)).2 i


variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ):
    let C:=D.A.toPhysicalChart
    let φ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun x=>C.ernst φ (restTimeWrittenSlice τ x)
    let Φ:=fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let β:=(D.critical.coefficient (.inr false):ℂ)+Complex.I*(D.critical.coefficient (.inr true):ℂ)
    ∃R≥1,∃K≥0,∀x:SpaceModel,R<‖x‖→DifferentiableAt ℝ Er x ∧ DifferentiableAt ℝ Φ x ∧
      restActualComplexCriticalFirstAt Er Φ (2*D.sameADMMass) β K x:=by
  intro C φ Er Φ β
  have mass:D.critical.coefficient (.inl (0,0))=2*D.sameADMMass:=by unfold RestActualOriginalPhysicalEndReceipt.sameADMMass;ring
  rw [←mass]
  refine rest_mass_the_logarithmic_Ernst_and_Maxwell_critical_remainders_need_only_the_true_differential_and_normalized_value_on_the_actual_ADM_tail D.critical φ D.cutDomain ?_ (rest_mass_actual_original_receipt_uniform_twist_log_far H τ D)
  refine ⟨D.productRadius,?_⟩
  intro x late z
  obtain ⟨hz,fr,fl,_⟩:=D.simultaneousCut x late
  have dj:=rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field H τ D z hz fr fl
  refine ⟨dj.differentiableAt,?_⟩
  intro i
  rw [chartPartial,dj.fderiv,chartB_axes,←rest_mass_actual_written_twist_is_corrected_Komar_time_row C z hz]
#print axioms rest_mass_the_original_real_Ernst_first_row_only_needs_the_true_slice_metric_and_Maxwell_potentials_not_an_independent_normalized_twist_on_the_whole_chart
#print axioms rest_mass_the_logarithmic_Ernst_and_Maxwell_critical_remainders_need_only_the_true_differential_and_normalized_value_on_the_actual_ADM_tail
#print axioms rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail
end
end EMClassification.Tod3.RestHarmonic