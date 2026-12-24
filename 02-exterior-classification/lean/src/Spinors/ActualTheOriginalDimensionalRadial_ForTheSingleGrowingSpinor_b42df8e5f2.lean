import integration_tod3.SpinActualSameGrowingBookCoreMassRegistered
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SpinRegularization RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators NNReal ENNReal Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

theorem actual_spin_original_coordinate_metric_entries_bound_the_physical_speed_of_the_true_dimensionful_logarithmic_ray
    (h : SpatialCov2) (y : SpaceModel) (hy : 0<‖y‖)
    (K₀:ℝ) (kp:0≤K₀)
    (H : ∀ i j,|(‖y‖^2 • h y) i j|≤K₀) :
    spinPhysicalQuadratic (h y) y.ofLp≤9*K₀ := by
  let r := ‖y‖
  let K := r^2 • h y
  have Z (i : Ix3) : |y i|≤r := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have b (i j : Ix3) : y i*K i j*y j≤K₀*r^2 := by
    have G := mul_le_mul (mul_le_mul (Z i) (H i j) (abs_nonneg _) (norm_nonneg _))
      (Z j) (abs_nonneg _) (by positivity : 0≤r*K₀)
    rw [←abs_mul,←abs_mul] at G
    exact (le_abs_self _).trans (G.trans_eq (by ring))
  have S : (∑ i : Ix3,∑ j : Ix3,y i*K i j*y j)≤(9*K₀)*r^2 := by
    have G := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>b i j))
    refine G.trans_eq ?_
    simp
    ring
  have q : (∑ i : Ix3,∑ j : Ix3,y i*K i j*y j)=r^2*spinPhysicalQuadratic (h y) y.ofLp := by
    unfold spinPhysicalQuadratic
    simp only [K,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [q] at S
  exact le_of_mul_le_mul_left (S.trans_eq (by ring)) (sq_pos_of_pos hy)


section
variable {M:Type*} [TopologicalSpace M]
theorem actual_spin_the_native_original_dimensional_speed_prices_the_registered_scalar_radial_derivative_defect_without_any_unit_metric_assumption
    (A : ActualSpatialMetricAtlas M) (W : Set M) (p : M) (s : ℝ)
    (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u)
    (E : SpaceModel→Tangent) (G : M→ℝ) (e : GraphUnitSphere→ℝ→ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s≤‖y‖→y∈A.halfWrittenTarget W p)
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (Kᵣ:ℝ) (kp:0≤Kᵣ)
    (slots : ∀ y : SpaceModel,Real.exp s≤‖y‖→∀ i j,|(‖y‖^2 • A.metric p y) i j|≤Kᵣ)
    (electric : ∀ a t,s≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) E y y=2*e a t)
    (er : ∀ y∈A.halfWrittenTarget W p,G ((A.chart p).symm y)=
      scalarGradError (u ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y) (E y)) :
    let U := fun a t=>u (actualMarkedPolarRayMap A p (a,t))
    let V := fun a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (u ∘ (A.chart p).symm) y) y
    (∀ a t,s≤t→HasDerivAt (U a) (V a t) t) ∧
    ContinuousOn (fun z : GraphUnitSphere×ℝ=>V z.1 z.2) {z|s≤z.2} ∧
    (∀ a t,s≤t→(2*V a t-U a t*e a t)^2≤(9*Kᵣ)*G (actualMarkedPolarRayMap A p (a,t))) := by
  intro U V
  let d := A.chart p
  let f := u ∘ d.symm
  let h := A.metric p
  let T := {z : GraphUnitSphere×ℝ|s≤z.2}
  have fs : ContDiffOn ℝ ∞ f d.target := us p
  have yr (a : GraphUnitSphere) (t : ℝ) (st : s≤t) :
      Real.exp s≤‖actualSpinPolarLog (a,t)‖ := by
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr st
  have C : MapsTo actualSpinPolarLog T d.target := fun z hz=>(tail _ (yr z.1 z.2 hz)).1
  have φ (a : GraphUnitSphere) (t : ℝ) (ht : s≤t) :
      actualMarkedPolarRayMap A p (a,t)=d.symm (actualSpinPolarLog (a,t)) := by
    classical
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (C ht)
  refine ⟨?_,?_,?_⟩
  · intro a t st
    let y := actualSpinPolarLog (a,t)
    have yc : y∈d.target := C st
    have Ud : DifferentiableAt ℝ f y :=
      ((fs y yc).contDiffAt (d.open_target.mem_nhds yc)).differentiableAt (by simp)
    have b : HasDerivAt (fun r=>actualSpinPolarLog (a,r)) y t :=
      (Real.hasDerivAt_exp t).smul_const a.val
    have q : HasDerivAt (f ∘ fun r=>actualSpinPolarLog (a,r)) ((fderiv ℝ f y) y) t :=
      Ud.hasFDerivAt.comp_hasDerivAt t b
    have K : ∀ᶠ r in 𝓝 t,actualSpinPolarLog (a,r)∈d.target :=
      (Real.continuous_exp.smul (continuous_const : Continuous fun _ : ℝ=>a.val)).continuousAt.eventually
        (d.open_target.mem_nhds yc)
    refine q.congr_of_eventuallyEq (K.mono fun r hr=>?_ )
    change u (actualMarkedPolarRayMap A p (a,r))=u (d.symm (actualSpinPolarLog (a,r)))
    apply congrArg u
    classical
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ hr
  · exact ((fs.continuousOn_fderiv_of_isOpen d.open_target (by simp)).comp
      actual_spinPolarLog_continuous.continuousOn C).clm_apply actual_spinPolarLog_continuous.continuousOn
  · intro a t st
    let y := actualSpinPolarLog (a,t)
    have yc : y∈d.target := C st
    have Wc := tail y (yr a t st)
    have y₀ : 0<‖y‖ := by unfold y; rw [actual_spinPolarLog_radius]; exact Real.exp_pos _
    have sq : sq3 ((actualSpinCoframe (h y)).mulVec y.ofLp)≤9*Kᵣ := by
      rw [actual_spin_physical_frame_norm_same_metric (h y) y.ofLp (sy y yc) (po y yc)]
      exact actual_spin_original_coordinate_metric_entries_bound_the_physical_speed_of_the_true_dimensionful_logarithmic_ray h y y₀ Kᵣ kp (slots y (yr a t st))
    have N := actual_native_radial_defect_paid_by_same_scalar_gradient h E f y y (sy y yc) (po y yc) (9*Kᵣ) sq
    have elec : actualNativeElectricCoefficient h E y y/2=e a t := by
      rw [electric a t st]; ring
    rw [elec] at N
    change (2*(fderiv ℝ f y) y-u (actualMarkedPolarRayMap A p (a,t))*e a t)^2≤
      (9*Kᵣ)*G (actualMarkedPolarRayMap A p (a,t))
    rw [φ a t st,er y Wc]
    exact N


end
section
variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] {A:ActualSpatialMetricAtlas M}
theorem ActualMarkedOneSidedRays.actual_original_unscaled_metric_prices_the_true_scalar_radial_packet_at_its_own_cylindrical_length
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (Cmap : C.map=actualMarkedPolarRayMap A p)
    (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u) (G : M→ℝ)
    (tail : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget W p)
    (Ec : ∀ i,ContinuousOn (fun y=>E p y i) (A.halfWrittenTarget W p))
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (Kᵣ:ℝ) (kp:0≤Kᵣ)
    (slots : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→∀ i j,|(‖y‖^2 • A.metric p y) i j|≤Kᵣ)
    (electric : ∀ a t,C.s₀≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) (E p) y y=2*C.electric a t)
    (er : ∀ y∈A.halfWrittenTarget W p,G ((A.chart p).symm y)=
      scalarGradError (u ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y) (E p y)) :
    let v := fun a t=>u (C.map (a,t))
    let dv := fun a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (u ∘ (A.chart p).symm) y) y
    let r := fun z : GraphUnitSphere×ℝ=>2*dv z.1 z.2-v z.1 z.2*C.electric z.1 z.2
    (∀ a t,t∈Ici C.s₀→HasDerivAt (v a) (dv a t) t) ∧
    (∀ a,ContinuousOn (dv a) (Ici C.s₀)) ∧
    AEStronglyMeasurable (fun z=>(r z)^2)
      (actualSpinAngularMeasure.prod (volume.restrict (Ici C.s₀))) ∧
    ∀ a t,t∈Ici C.s₀→(r (a,t))^2≤(9*Kᵣ)*G (C.map (a,t)) := by
  intro v dv r
  let d := A.chart p
  let O := A.halfWrittenTarget W p
  let J := {z : GraphUnitSphere×ℝ|C.s₀≤z.2}
  have hJ : MeasurableSet J := measurableSet_Ici.preimage measurable_snd
  have T : MapsTo actualSpinPolarLog J O := fun z hz=>tail _ (by
    rw [actual_spinPolarLog_radius]; exact Real.exp_le_exp.mpr hz)
  have native (z : GraphUnitSphere×ℝ) (hz : z∈J) : C.map z=d.symm (actualSpinPolarLog z) := by
    classical
    rw [Cmap]
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (T hz).1
  obtain ⟨P,Q,H⟩ := actual_spin_the_native_original_dimensional_speed_prices_the_registered_scalar_radial_derivative_defect_without_any_unit_metric_assumption A W p C.s₀
    u us (E p) G C.electric tail sy po Kᵣ kp slots electric er
  have zc : ContinuousOn (fun z : GraphUnitSphere×ℝ=>v z.1 z.2) J :=
    ((us p).continuousOn.comp actual_spinPolarLog_continuous.continuousOn (fun z hz=>(T hz).1)).congr
      (fun z hz=>congrArg u (native z hz))
  have term := actual_native_electric_radial_true_vector_continuous_on O (A.metric p) (E p)
    (fun i j=>(A.metricSmooth p i j).mono inter_subset_left)
    (fun z hz=>sy z hz.1) (fun z hz=>po z hz.1) Ec
  have ec : ContinuousOn (fun z : GraphUnitSphere×ℝ=>C.electric z.1 z.2) J :=
    (((term.comp actual_spinPolarLog_continuous.continuousOn T).div_const 2)).congr (fun z hz=>by
      have ex := electric z.1 z.2 hz
      dsimp at ex ⊢
      rw [ex]
      ring)
  have rc : ContinuousOn (fun z=>(r z)^2) J := ((Q.const_mul 2).sub (zc.mul ec)).pow 2
  let ν := actualSpinAngularMeasure.prod (volume.restrict (Ici C.s₀))
  have Jae : ∀ᵐ z ∂ν,z∈J :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hJ).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)
  have rM : AEStronglyMeasurable (fun z=>(r z)^2) ν := by
    let w := J.piecewise (fun z=>(r z)^2) (fun _=>0)
    have wm : Measurable w := rc.measurable_piecewise continuous_const.continuousOn hJ
    exact wm.aestronglyMeasurable.congr (Jae.mono fun z hz=>piecewise_eq_of_mem _ _ _ hz)
  refine ⟨?_,?_,rM,?_⟩
  · intro a t ht
    simpa only [v,Cmap] using P a t ht
  · intro a
    exact Q.comp ((continuous_const : Continuous fun _ : ℝ=>a).prodMk continuous_id).continuousOn
      (fun _ h=>h)
  · intro a t ht
    simpa only [r,v,Cmap] using H a t ht


variable [T2Space M] [LocallyCompactSpace M]
theorem ActualMarkedOneSidedRays.actual_same_dimensional_original_H_keeps_a_positive_original_core_mass_for_its_scaled_growing_test
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (i : I) (Cmap : C.map=actualMarkedPolarRayMap A p)
    (Wm : MeasurableSet W) (U : Set M) (Um : MeasurableSet U) (Uc : IsCompact (closure U))
    (ann : ∀ a t,t∈Ioc C.s₀ (C.s₀+1)→C.map (a,t)∈U)
    (F : ActualC30RMarkedSpinLift A)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (inverse : ∀ j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (Λ : M→ℝ)
    (tag : ∀ a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t)
    (same : ∀ n,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x)
    (seed : ∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (Λlim : ∀ a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1))
    (E₀ : ℝ) (Ed : ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (Eprice : ∀ a,(∫ t in Ici C.s₀,|C.electric a t-1|)≤E₀)
    (tail : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget W p)
    (Ec : ∀ j,ContinuousOn (fun y=>E p y j) (A.halfWrittenTarget W p))
    (sy : ∀ y∈(A.chart p).target,∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (Kᵣ:ℝ) (kp:0≤Kᵣ)
    (slots : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→∀ j k,|(‖y‖^2 • A.metric p y) j k|≤Kᵣ)
    (electric : ∀ a t,C.s₀≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) (E p) y y=2*C.electric a t)
    (g : ℕ→M→ℝ) (g₀ : ∀ n x,x∈W→0≤g n x)
    (gI : ∀ n,IntegrableOn (g n) W A.volume)
    (gL : Tendsto (fun n=>∫ x in W,g n x ∂A.volume) atTop (𝓝 0)) :
    let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
    let τ := fun n x=>ε n*(D.markedWeight x:ℝ)
    let v := fun n x=>F.markedPhysicalSpinRegularizer (τ n) (ψ n) x
    (∀ n y,y∈A.halfWrittenTarget W p→g n ((A.chart p).symm y)=
      scalarGradError (v n ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (v n ∘ (A.chart p).symm) y) (E p y)) →
    ∃ γ : ℝ,0<γ ∧ ∀ᶠ n in atTop,
      γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) (τ n) (ψ n) := by
  intro ε τ v er
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have ε₀ (n : ℕ) : 0<ε n := by unfold ε; positivity
  have εL : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R] with n hn
    change R≤(n:ℝ)+1
    linarith only [hn]
  have τ₀ (n : ℕ) (x : M) : 0<τ n x :=
    mul_pos (ε₀ n) (D.actual_marked_seed_weight_at_most_one x).1
  have τU (n : ℕ) (x : M) : τ n x≤ε n :=
    (mul_le_mul_of_nonneg_left (D.actual_marked_seed_weight_at_most_one x).2 (ε₀ n).le).trans_eq (mul_one _)
  have τS (n : ℕ) : ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) := by
    intro j
    exact contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) j)
  have τC (n : ℕ) : Continuous (τ n) := (NNReal.continuous_coe.comp D.markedWeight_continuous).const_mul _
  have vS (n : ℕ) : restActualSpatialWrittenSmooth A (v n) :=
    (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)).1
  have vC (n : ℕ) : Continuous (v n) :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      ((F.physical_squaredNorm_continuous_from_native_tests (ψ n) (fun j k=>(ψS n j k).continuousOn)).add ((τC n).pow 2)))
  have qC (n : ℕ) : Continuous (F.actualGrowingCoreAmplitude (τ n) (ψ n)) := by
    have Q := F.actual_marked_normalized_spinor_smooth (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)
    exact Real.continuous_sqrt.comp (F.physical_squaredNorm_continuous_from_native_tests _
      (fun j k=>(Q j k).continuousOn))
  let dv := fun n a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (v n ∘ (A.chart p).symm) y) y
  have pkt (n : ℕ) := C.actual_original_unscaled_metric_prices_the_true_scalar_radial_packet_at_its_own_cylindrical_length p Cmap (v n) (vS n) (g n)
    tail Ec sy po Kᵣ kp slots electric (er n)
  have lim := C.actual_same_corrected_growing_spinor_preserves_prescribed_endpoint actualSpinAngularMeasure i
    F ψ₀ ψ Λ tag same seed Λlim Ed ε ε₀
  exact C.actual_growing_same_Book_spinor_has_positive_unscaled_core_mass actualSpinAngularMeasure Wm U Um ann
    F ψ τ τ₀ ε (fun n x _=>τU n x) εL E₀ Ed Eprice g g₀ gI gL dv (9*Kᵣ) (by positivity)
    (fun n=>(((vC n).pow 2).continuousOn.integrableOn_compact Uc).mono_set subset_closure)
    (fun n=>(((qC n).pow 2).continuousOn.integrableOn_compact Uc).mono_set subset_closure)
    (fun n=>(pkt n).2.1) (fun n=>(pkt n).1) lim (fun n=>(pkt n).2.2.1) (fun n=>(pkt n).2.2.2)


end
#print axioms actual_spin_original_coordinate_metric_entries_bound_the_physical_speed_of_the_true_dimensionful_logarithmic_ray
#print axioms actual_spin_the_native_original_dimensional_speed_prices_the_registered_scalar_radial_derivative_defect_without_any_unit_metric_assumption
#print axioms ActualMarkedOneSidedRays.actual_original_unscaled_metric_prices_the_true_scalar_radial_packet_at_its_own_cylindrical_length
#print axioms ActualMarkedOneSidedRays.actual_same_dimensional_original_H_keeps_a_positive_original_core_mass_for_its_scaled_growing_test
end
end EMClassification.Tod3.SpinEnd