import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_FROM_SAME_WEAK_TRUNCATION
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ZERO_PRESSURE_SHIFT_L2_PRICE

open Set Filter Function Matrix MeasureTheory Metric
open scoped Topology BigOperators
namespace EMClassification.Tod4
noncomputable section

theorem actualOuter_native_graph_zero_flux_reuses_same_radial_chord
    (G : Cov2) (z : SpaceTimeModel) (D : SpaceModel→L[ℝ]ℝ) :
    actualOuterNativeGraphFluxPair G z 0 D=
      actualOuterPhysicalFluxPair G z (horizonWrittenDualVector D) (horizonWrittenDualVector D) 0 := by
  unfold actualOuterNativeGraphFluxPair actualOuterPhysicalFluxPair
  rw [horizon_written_dual_vector_zero]
  have E : actualOuterSlopeChord (0:SpaceModel) 1=actualOuterSlopeChord (horizonWrittenDualVector D) 0 := by
    funext x i
    simp [actualOuterSlopeChord]
  rw [E]

/-- The original weak outer annulus now consumes the actual
unclipped spacelike pressure, not a separately supplied bound on
the true graph slope. Its source pairing is the same inverse
metric time column paid by the original logarithmic shift. -/
theorem actualOuter_same_physical_weak_annulus_has_uniform_height
    (R R₀ B : ℝ) (R0 : 0<R) (R00 : 1<R₀) (B0 : 0<B)
    (u : SpaceModel→ℝ) (G : Cov2) (z : SpaceModel→SpaceTimeModel)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (A J b m₀ Mt ma K : ℝ) (J0 : 0≤J) (b0 : 0<b) (m00 : 0<m₀)
    (Mt0 : 0≤Mt) (ma0 : 0<ma) (K0 : 0≤K)
    (static : Set SpaceModel) (Sm : MeasurableSet static) (pair : SpaceModel→ℝ) :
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
    (∀ x∈static,0≤pair x)→IntegrableOn pair ann volume→
    IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) ann volume→
    (∫ x in ann,pair x)+(∫ x in static,pair x)=0→
    ∀ x∈ball (0:SpaceModel) (2*R), R₀<‖x‖→|u x|≤
      B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        ((L:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(P*Real.sqrt (128*Real.pi)/k)) := by
  intro ann w M D k L P D0 Q U V I I' E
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
  exact actualOuter_same_maximal_weak_graph_gives_radius_independent_height R R₀ B k P
    R0 (zero_lt_one.trans R00) B0 k0 P0 u L C S
      (fun x X h=>⟨(Q x ⟨h,X⟩).1,(each x ⟨h,X⟩).1⟩)
      static Sm a pair price (fun x X _=>(each x X).2) U V I I' E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_graph_zero_flux_reuses_same_radial_chord
#print axioms EMClassification.Tod4.actualOuter_same_physical_weak_annulus_has_uniform_height