import TOD4_GRAPH_ACTUAL_OUTER_SEMANTIC_SAME_WEAK_PRESSURE_HEIGHT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-! On the actual doubled filling the unaltered spatial part of the
Cartesian outer end can be integrated in its original harmonic
coordinates. The static remainder contributes only a sign, and can be
left on its native geometric measure through the signed join. -/
private theorem c30rTod5_annulus_weak_energy_Young
    (c a b q r : ℝ) (c0 : 0<c) (Q : c*b^2≤q-r) (R : -r≤a*b) :
    c^2*b^2≤2*c*q+a^2 := by
  have H := mul_le_mul_of_nonneg_left Q (show 0≤2*c by positivity)
  have J := mul_le_mul_of_nonneg_left R (show 0≤2*c by positivity)
  have K := sq_nonneg (a-c*b)
  nlinarith only [H,J,K]

theorem c30rTod5_the_true_Cartesian_exterior_weak_flux_inequality_already_controls_the_exact_same_signed_test_energy
    (U : Set SpaceModel) (Um : MeasurableSet U)
    (u : SpaceModel→ℝ) (B : ℝ) (B0 : 0<B)
    (A : SpaceModel→(SpaceModel→L[ℝ] ℝ)→(SpaceModel→L[ℝ] ℝ)→ℝ) (c : ℝ) (c0 : 0<c)
    (w : SpaceModel→ℝ) (same : w = actualOuterSignedHeightTruncation B u)
    (uD : ∀ x∈U,DifferentiableAt ℝ u x)
    (Gw G0 : SpaceModel→ℝ) (Gw0 : ∀ x,Gw x=‖fderiv ℝ w x‖)
    (price : ∀ x∈U, -A x 0 (fderiv ℝ w x)≤G0 x*Gw x)
    (secant : ∀ x∈U,B < |u x|→
      c*‖fderiv ℝ u x‖^2≤A x (fderiv ℝ u x) (fderiv ℝ u x)-A x 0 (fderiv ℝ u x))
    (pair : SpaceModel→ℝ)
    (read : ∀ x∈U,pair x = if B < |u x| then A x (fderiv ℝ u x) (fderiv ℝ w x) else 0)
    (Ip : IntegrableOn pair U volume)
    (Ig : IntegrableOn (fun x=>Gw x^2) U volume)
    (I0 : IntegrableOn (fun x=>G0 x^2) U volume)
    (weak : (∫ x in U,pair x)≤0) :
    (∫ x in U,Gw x^2) ≤ (∫ x in U,G0 x^2)/(c^2) := by
  have point (x : SpaceModel) (X : x∈U) :
      c^2*Gw x^2≤2*c*pair x+G0 x^2 := by
    have W : fderiv ℝ w x = if B < |u x| then fderiv ℝ u x else 0 := by
      rw [same,actualOuterGraph_same_signed_truncation_gradient B B0 u x (uD x X)]
    by_cases P : B < |u x|
    · have Q := secant x X P
      have R := price x X
      rw [ite_eq_left P] at W
      rw [Gw0,W] at R
      rw [read x X,ite_eq_left P,Gw0,W]
      exact c30rTod5_annulus_weak_energy_Young c (G0 x) (‖fderiv ℝ u x‖)
        (A x (fderiv ℝ u x) (fderiv ℝ u x)) (A x 0 (fderiv ℝ u x)) c0 Q R
    · rw [ite_eq_right P] at W
      rw [read x X,ite_eq_right P,Gw0,W]
      simp only [norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add]
      exact sq_nonneg _
  have A' : ∀ᵐ x ∂((volume : Measure SpaceModel).restrict U),
      c^2*Gw x^2≤2*c*pair x+G0 x^2 := by
    exact (ae_restrict_iff' Um).mpr (Eventually.of_forall point)
  have Q := integral_mono_ae (Ig.const_mul (c^2)) ((Ip.const_mul (2*c)).add I0) A'
  change (∫ x in U,c^2*Gw x^2)≤∫ x in U,2*c*pair x+G0 x^2 at Q
  rw [integral_const_mul,integral_add (Ip.const_mul (2*c)) I0,integral_const_mul] at Q
  have Z := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*c by positivity) weak
  apply (le_div_iff₀ (sq_pos_of_pos c0)).mpr
  rw [mul_comm]
  linarith only [Q,Z]

theorem c30rTod5_the_same_original_Cartesian_annulus_weak_flux_inequality_gives_uniform_height_without_recharting_any_static_join
    (R R₀ B c K : ℝ) (R0 : 0<R) (R00 : 0<R₀) (B0 : 0<B) (c0 : 0<c) (K0 : 0≤K)
    (u : SpaceModel→ℝ) (L : NNReal)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (Diff : ∀ x∈ball (0:SpaceModel) (2*R),R₀<‖x‖→
      DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖≤(L:ℝ))
    (A : SpaceModel→(SpaceModel→L[ℝ]ℝ)→(SpaceModel→L[ℝ]ℝ)→ℝ)
    (pair : SpaceModel→ℝ) :
    let ann := {x : SpaceModel | R₀<‖x‖}∩ball (0:SpaceModel) (2*R)
    let w := actualOuterSignedHeightTruncation B u
    (∀ x∈ann,-A x 0 (fderiv ℝ w x)≤
      (K*actualOuterGraphShiftL2Majorant x)*‖fderiv ℝ w x‖)→
    (∀ x∈ann,B < |u x|→c*‖fderiv ℝ u x‖^2≤
      A x (fderiv ℝ u x) (fderiv ℝ u x)-A x 0 (fderiv ℝ u x))→
    (∀ x∈ann,pair x=if B < |u x| then A x (fderiv ℝ u x) (fderiv ℝ w x) else 0)→
    IntegrableOn pair ann volume→
    IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) ann volume→
    (∫ x in ann,pair x)≤0→
    ∀ x∈ball (0:SpaceModel) (2*R), R₀<‖x‖→|u x|≤
      B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        ((L:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(K*Real.sqrt (128*Real.pi)/c)) := by
  intro ann w price secant read Ipair Iw weak
  let f := actualOuterGraphShiftL2Majorant
  let G₀ := fun x=>K*f x
  let E := K*Real.sqrt (128*Real.pi)/c
  have E0 : 0≤E := by
    exact div_nonneg (mul_nonneg K0 (Real.sqrt_nonneg _)) c0.le
  have Ann : MeasurableSet ann := (isOpen_lt continuous_const continuous_norm).measurableSet.inter measurableSet_ball
  obtain ⟨FLp,Fbound⟩ := actualOuter_same_physical_logarithmic_shift_has_uniform_square_budget
  have IF : Integrable (fun x=>f x^2) (volume : Measure SpaceModel) :=
    (memLp_two_iff_integrable_sq FLp.aestronglyMeasurable).mp FLp
  have G0I : Integrable (fun x=>G₀ x^2) (volume : Measure SpaceModel) := by
    simpa only [G₀,mul_pow] using IF.const_mul (K^2)
  have J := c30rTod5_the_true_Cartesian_exterior_weak_flux_inequality_already_controls_the_exact_same_signed_test_energy
    ann Ann u B B0 A c c0 w rfl (fun x X=>(Diff x X.2 X.1).1)
    (fun x=>‖fderiv ℝ w x‖) G₀ (fun _=>rfl) price secant pair read Ipair Iw G0I.integrableOn weak
  have Gprice : (∫ x in ann,G₀ x^2)≤K^2*(128*Real.pi) := by
    calc
      _≤∫ x,G₀ x^2 := setIntegral_le_integral G0I (Eventually.of_forall (fun _=>sq_nonneg _))
      _=K^2*∫ x,f x^2 := by simp only [G₀,mul_pow,integral_const_mul]
      _≤_ := mul_le_mul_of_nonneg_left Fbound (sq_nonneg _)
  have normE : E^2=K^2*(128*Real.pi)/c^2 := by
    unfold E
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have wt : (∫ x in ann,‖fderiv ℝ w x‖^2)≤E^2 :=
    J.trans ((div_le_div_of_nonneg_right Gprice (sq_nonneg _)).trans_eq normE.symm)
  exact actualOuterHeight_uniform_from_same_physical_annulus_clipped_energy
    R R₀ B E R0 R00 B0 E0 u L C S Diff Iw wt

theorem c30rTod5_the_actual_old_pressure_in_its_own_Cartesian_annulus_with_its_true_nonpositive_weak_flux_has_uniform_height
    (R R₀ B : ℝ) (R0 : 0<R) (R00 : 1<R₀) (B0 : 0<B)
    (u : SpaceModel→ℝ) (G : Cov2) (z : SpaceModel→SpaceTimeModel)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (A J b m₀ Mt ma K : ℝ) (J0 : 0≤J) (b0 : 0<b) (m00 : 0<m₀)
    (Mt0 : 0≤Mt) (ma0 : 0<ma) (K0 : 0≤K)
    (pair : SpaceModel→ℝ) :
    let ann := {x : SpaceModel | R₀<‖x‖}∩ball (0:SpaceModel) (2*R)
    let w := actualOuterSignedHeightTruncation B u
    let M := max 1 ((A+2*J)/b)
    let D := A+2*J*M
    let k := (m₀/Real.sqrt D)*b
    let L := (⟨M,zero_le_one.trans (le_max_left _ _)⟩ : NNReal)
    let P := 3*Mt/ma*K
    (0<D)→
    (∀ x∈ann,DifferentiableAt ℝ u x ∧
      let q := (G (z x))⁻¹
      let p := horizonWrittenDualVector (fderiv ℝ u x)
      let a := -q 0 0
      (G (z x)).det<0 ∧ q.transpose=q ∧
      m₀≤Real.sqrt (-(G (z x)).det) ∧ Real.sqrt (-(G (z x)).det)≤Mt ∧
      0<a ∧ a≤A ∧ ma≤Real.sqrt a ∧
      (∀ i : Ix3,|q i.succ 0|≤K*actualOuterGraphShiftL2Majorant x) ∧
      |-(∑ i : Ix3,q i.succ 0*p i)|≤J*‖p‖ ∧
      b*‖p‖^2≤(∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j) ∧
      0<stationaryGraphPressure G (actualOuterSlopeChord p 1) (z x))→
    (∀ x∈ann,pair x=if B < |u x| then
        actualOuterNativeGraphFluxPair G (z x) (fderiv ℝ u x) (fderiv ℝ w x) else 0)→
    IntegrableOn pair ann volume→
    IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) ann volume→
    (∫ x in ann,pair x)≤0→
    ∀ x∈ball (0:SpaceModel) (2*R), R₀<‖x‖→|u x|≤
      B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        ((L:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(P*Real.sqrt (128*Real.pi)/k)) := by
  intro ann w M D k L P D0 Q U I I' E
  have k0 : 0<k := by dsimp only [k]; exact mul_pos (div_pos m00 (Real.sqrt_pos.mpr D0)) b0
  have P0 : 0≤P := by dsimp only [P]; positivity
  let a := fun x=>actualOuterNativeGraphFluxPair G (z x)
  have each (x : SpaceModel) (X : x∈ann) :
      ‖fderiv ℝ u x‖≤L ∧ k*‖fderiv ℝ u x‖^2≤
        a x (fderiv ℝ u x) (fderiv ℝ u x)-a x 0 (fderiv ℝ u x) := by
    obtain ⟨_,N,Y,mL,_,q0,qU,_,_,aP,bP,hP⟩ := Q x X
    obtain ⟨J',_,P'⟩ := actualOuter_admissible_slope_controls_original_weak_flux G (z x)
      (fderiv ℝ u x) N Y A J b m₀ m00 b0 J0 mL q0 qU aP bP hP
    change ‖fderiv ℝ u x‖≤M ∧ _
    refine ⟨J',?_⟩
    change k*‖fderiv ℝ u x‖^2≤
      actualOuterPhysicalFluxPair G (z x) (horizonWrittenDualVector (fderiv ℝ u x))
        (horizonWrittenDualVector (fderiv ℝ u x)) 1-
        actualOuterNativeGraphFluxPair G (z x) 0 (fderiv ℝ u x)
    rw [actualOuter_native_graph_zero_flux_reuses_same_radial_chord]
    exact P'
  have price (x : SpaceModel) (X : x∈ann) :
      -a x 0 (fderiv ℝ w x)≤(P*actualOuterGraphShiftL2Majorant x)*‖fderiv ℝ w x‖ := by
    obtain ⟨_,N,_,_,MtU,_,_,maL,KX,_,_,_⟩ := Q x X
    have A0 : 0≤actualOuterGraphShiftL2Majorant x := by
      have M' : x∈{z : SpaceModel|1<‖z‖} := R00.trans X.1
      rw [actualOuterGraphShiftL2Majorant,indicator_of_mem M']
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.log_nonneg (R00.trans X.1).le)
    exact actualOuter_native_graph_flux_pair_at_zero_pays_same_physical_shift G (z x)
      (fderiv ℝ w x) N Mt ma (actualOuterGraphShiftL2Majorant x) K Mt0 ma0 K0 A0 MtU maL KX
  exact c30rTod5_the_same_original_Cartesian_annulus_weak_flux_inequality_gives_uniform_height_without_recharting_any_static_join R R₀ B k P
    R0 (zero_lt_one.trans R00) B0 k0 P0 u L C S
      (fun x X h=>⟨(Q x ⟨h,X⟩).1,(each x ⟨h,X⟩).1⟩)
      a pair price (fun x X _=>(each x X).2) U I I' E


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_pressure_in_its_own_Cartesian_annulus_with_its_true_nonpositive_weak_flux_has_uniform_height
