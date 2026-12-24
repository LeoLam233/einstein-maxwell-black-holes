import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_PREHARMONIC_PHYSICAL_FIELDS_R9
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_HODGE_NATIVE_ORIENTATION_R2
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_INPUT_PHYSICAL_REST_CHART_R9
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_FULL_NATIVE_ORIENTATION_R2
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_EXISTENCE_GLOBAL_INVERSE
import integration_tod3.StationaryActualFullyNormalizedErnst
/-! Actual native input of the harmonic end. The original metric,
field and both chosen original primitives are used literally. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_preharmonic_fields_read_the_exact_original_ernst_record
    (H:ClassificationInput (M:=M) (S:=S)) (Q:ActualNormalizedErnstPotentials H) (a:ℝ) (a0:0<a) (m:SpaceModel) (R₀:ℝ) :
    ∃ R≥R₀,∃ o:ActualOrientationOn H.outside,∃ u v:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel u y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel v y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,u (H.flow.eval t y)=u y ∧ v (H.flow.eval t y)=v y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖u (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖v (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
      ∃ P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R),
      P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 m ∧
      P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m ∧
      P.a=H.normOriginalSameRestPotential u a a0 m ∧
      P.b=H.normOriginalSameRestPotential v a a0 m ∧
      (∀z∈normActualRestPhysicalFarCoordinates R,∀p:M,
        H.normTailPhysicalPoint ((normOriginalRestActualFourFrame a a0 m).symm z)∈(extChartAt STModel p).source→
        P.σ=H.normActualPreharmonicAmbientOrientation o p a a0 m z) ∧
      o=Q.o ∧ u=Q.a ∧ v=Q.b := by
  let o:=Q.o
  let u:=Q.a
  let v:=Q.b
  have U:=Q.aDeriv
  have V:=Q.bDeriv
  have S:∀y∈H.outside,∀t:ℝ,u (H.flow.eval t y)=u y ∧ v (H.flow.eval t y)=v y:=
    fun y hy t=>⟨Q.aFlow y hy t,Q.bFlow y hy t⟩
  let Rₚ:=max (1:ℝ) Q.radiusMaxwell
  have Rₚ0:0<Rₚ:=zero_lt_one.trans_le (le_max_left _ _)
  let β:=H.selectedEnd.exponent/2
  have bp:0<β:=half_pos H.selectedEnd.af.1
  let B₀:=max (0:ℝ) Q.Mmaxwell+1
  have b0:0<B₀:=add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  let Cₚ:=β*B₀
  have Cₚ0:0<Cₚ:=mul_pos bp b0
  have bound:Q.Mmaxwell≤originalPotentialPrice Cₚ β:=by
    have e:Cₚ/β=B₀:=by dsimp [Cₚ];rw [mul_comm,mul_div_cancel_right₀ _ bp.ne']
    have h:0≤6*Cₚ/(2:ℝ)^(-1-β):=div_nonneg (mul_nonneg (by norm_num) Cₚ0.le) (Real.rpow_nonneg (by norm_num) _)
    unfold originalPotentialPrice
    rw [e]
    exact (le_max_right (0:ℝ) Q.Mmaxwell).trans ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right h))
  have Price:∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖→
        ‖u (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ β*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖v (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ β*‖x‖^(-H.selectedEnd.exponent/2:ℝ):=by
    intro x hx
    have W:Q.radiusMaxwell<‖x‖:= (le_max_right (1:ℝ) Q.radiusMaxwell).trans_lt
      ((le_add_of_nonneg_right (show 0≤(1:ℝ) by norm_num)).trans_lt ((le_max_right _ _).trans_lt hx))
    have D:=Q.MaxwellDecay x W
    have h:=mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg (norm_nonneg x) (-H.selectedEnd.exponent/2:ℝ))
    exact ⟨D.1.trans h,D.2.trans h⟩
  obtain ⟨T₁,T₁H,Floor⟩ := H.tailSpatial_floor
  obtain ⟨T₂,_,Equations⟩ := H.norm_actual_preharmonic_same_fields_is_electrovac a a0 m
  let T:=max T₁ T₂
  have HT : H.R≤T := T₁H.trans (le_max_left _ _)
  have T0 : 0≤T := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans HT
  obtain ⟨R,RR,Raw⟩ := norm_actual_original_constant_rest_far_cofinal a a0 m T T0 R₀
  let O:=normActualRestPhysicalFarCoordinates R
  let J:=(normOriginalRestActualFourFrame a a0 m).symm
  let g:=H.normActualSamePhysicalPreharmonicRestMetric a a0 m
  let F:=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m
  let B:=actualCoordinatePull J (H.normRealTailWrittenTensor (actualOrientedDual o H.g H.F))
  let e:=H.normOriginalSameRestPotential u a a0 m
  let b:=H.normOriginalSameRestPotential v a a0 m
  have Oo : IsOpen O:=norm_actual_rest_physical_far_open R
  have r₁ (x) (X:x∈O) : T₁<‖normOriginalRestDensitySpatialCL (J x)‖ :=
    (le_max_left _ _).trans_lt (Raw x X)
  have r₂ (x) (X:x∈O) : T₂<‖normOriginalRestDensitySpatialCL (J x)‖ :=
    (le_max_right _ _).trans_lt (Raw x X)
  have rx (x) (X:x∈O) : H.R<‖normOriginalRestDensitySpatialCL (J x)‖ := T₁H.trans_lt (r₁ x X)
  obtain ⟨σ,σ0,BR,Osgn⟩ := H.norm_actual_preharmonic_hodge_with_native_orientation o a a0 m T₁ T₁H Floor
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>g z i j) O :=
    (H.norm_actual_original_same_preharmonic_fields_smooth a a0 m H.g H.g_smooth H.metric_stationary i j).mono rx
  have Fs (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>F z i j) O :=
    (H.norm_actual_original_same_preharmonic_fields_smooth a a0 m H.F H.F_smooth H.field_stationary i j).mono rx
  have Frame (x) (X:x∈O) : ∃ A:FourMatrix,IsUnit A.det∧g x=A.transpose*ηLorentzFour*A :=
    H.norm_actual_preharmonic_frame_is_same_Lorentz a a0 m x (rx x X) (Floor _ (r₁ x X))
  have Gneg (x) (X:x∈O) : (g x).det<0 := by
    obtain ⟨A,D,E⟩ := Frame x X
    rw [E,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    nlinarith only [sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp D)]
  have Gsym (x:SpaceTimeModel) : (g x).transpose=g x := by
    let K:=actualChartJacobian J x
    let G₀ : Cov2 := H.normRealTailWrittenTensor H.g
    change (K.transpose*G₀ (J x)*K).transpose=_
    apply norm_actual_two_matrix_pull_preserves_symmetry
    ext i j
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have Falt (x:SpaceTimeModel) (_:x∈O) : (F x).transpose= -F x := by
    let K:=actualChartJacobian J x
    let F₀ : Cov2 := H.normRealTailWrittenTensor H.F
    change (K.transpose*F₀ (J x)*K).transpose=_
    exact norm_actual_two_matrix_pull_preserves_alternating K _
      (H.norm_raw_original_stationary_tensor_twoby_two_alternates (J x))
  have Gb (x:SpaceTimeModel) (X:x∈O) : g x 0 0<0 :=
    H.norm_actual_preharmonic_time_entry_negative a a0 m x (rx x X)
  have ED (x:SpaceTimeModel) (X:x∈O) : HasFDerivAt e (chartB F x (eAxis 0)) x :=
    H.norm_actual_same_rest_potential_reads_true_scaled_contraction H.F u H.F_alt U
      a a0 m x (rx x X)
  have BD (x:SpaceTimeModel) (X:x∈O) :
      HasFDerivAt b (chartB (restWrittenSignedDual σ g F) x (eAxis 0)) x := by
    have D := H.norm_actual_same_rest_potential_reads_true_scaled_contraction
      (actualOrientedDual o H.g H.F) v (actualOrientedDual_isAlternating o H.g H.F)
      V a a0 m x (rx x X)
    change HasFDerivAt b (chartB B x (eAxis 0)) x at D
    have Bx : B x=restWrittenSignedDual σ g F x := BR x (r₁ x X)
    have E : chartB B x (eAxis 0)=chartB (restWrittenSignedDual σ g F) x (eAxis 0) := by
      rw [norm_actual_physical_stationary_row_as_coordinate_covector,norm_actual_physical_stationary_row_as_coordinate_covector,Bx]
    rwa [E] at D
  let P : RestActualOriginalStationaryFields O :=
    { isOpen := Oo
      g := g
      F := F
      a := e
      b := b
      σ := σ
      sign := σ0
      gSmooth := Gs
      FSmooth := Fs
      aSmooth := norm_actual_same_primitive_smooth_from_actual_tensor_derivative O Oo e F ED (Fs 0)
      bSmooth := norm_actual_same_primitive_smooth_from_actual_tensor_derivative O Oo b
        (restWrittenSignedDual σ g F) BD (norm_actual_preharmonic_signed_dual_is_smooth O g F σ Gs Fs Gneg 0)
      sym := Gsym
      alt := Falt
      neg := Gneg
      timeNeg := Gb
      frame := Frame
      stationary := by
        intro x X i j
        change chartPartial (fun z=>g z i j) x 0=0
        apply norm_actual_true_written_stationary_time_partial_zero _ x
          (((Gs i j x X).contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp))
        intro t
        exact congrArg (fun A:FourMatrix=>A i j) (norm_actual_constant_original_rest_pull_shifts_same_stationary_time
          (H.normRealTailWrittenTensor H.g) a a0 m (H.norm_real_tail_writtenTensor_shifts_same_stationary_time H.g) x t)
      aRead := by
        intro x X i
        unfold chartPartial
        rw [(ED x X).fderiv,chartB_axes]
      bRead := by
        intro x X i
        unfold chartPartial
        rw [(BD x X).fderiv,chartB_axes]
      physical := fun x X=>Equations x (r₂ x X) }
  exact ⟨R,RR,o,u,v,U,V,S,⟨Rₚ,Rₚ0,Cₚ,Cₚ0,Price⟩,P,rfl,rfl,rfl,rfl,fun z Z p hp=>Osgn z (r₁ z Z) p hp,rfl,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_fields_read_the_exact_original_ernst_record

/-! The actual four harmonic chart functions are now produced on an
original input. This identifies the original g/F and both original
Maxwell primitives in the same harmonic coordinates. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_original_harmonic_chart_keeps_the_exact_ernst_orientation_and_both_Maxwell_potentials
    (H:ClassificationInput (M:=M) (S:=S)) (Q₀:ActualNormalizedErnstPotentials H) :
    ∃ a:ℝ,∃a0:0<a,∃m:SpaceModel,∃ δ>0,δ<1 ∧ δ<H.selectedEnd.exponent ∧ δ≤H.selectedEnd.exponent/2 ∧
    ∃ o:ActualOrientationOn H.outside,∃ p q:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel p y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel q y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,p (H.flow.eval t y)=p y ∧ q (H.flow.eval t y)=q y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖p (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖q (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
    ∃ T≥H.R,
      (∀i j:Ix4,∃K≥0,NormActualRelativeEndTwoJet
          (fun y=>H.normActualSamePhysicalPreharmonicRestSpatial a a0 m y i j) (originalRestFlatMetric i j)
          {x:SpaceModel|T<‖x‖} H.selectedEnd.exponent K) ∧
      (∀z:SpaceTimeModel,T<‖normOriginalRestDensitySpatialCL z‖→
        H.normActualSamePhysicalPreharmonicRestMetric a a0 m z=
          H.normActualSamePhysicalPreharmonicRestSpatial a a0 m (normOriginalRestDensitySpatialCL z)) ∧
    ∃ R≥H.R,∃c:ℝ,∃V:Set SpaceTimeModel,∃ u:Ix4→SpaceModel→ℝ,∃η>0,
      η*normActualRestWholeShearBudget<1 ∧
      (∀i:Ix4,ContDiff ℝ 2 (u i) ∧ u i 0=0 ∧
        (∀j:Ix3,NormHarmonicSourcePrice δ (1/2) η (graphDir (endUnitAxis j) (u i))) ∧
        ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) (1/2) η
          (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u i)))) ∧
      normActualRestPhysicalFarCoordinates c⊆V ∧
      ∃ P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R),
      ∃ A:RestActualSolvedHarmonicShear P V,
        P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 m ∧
        P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m ∧
        P.a=H.normOriginalSameRestPotential p a a0 m ∧
        P.b=H.normOriginalSameRestPotential q a a0 m ∧
        A.coordinates=normActualRestWholeHarmonicCoordinates u ∧
        A.toPhysicalChart.metric=actualCoordinatePull A.inverseChart
          (H.normActualSamePhysicalPreharmonicRestMetric a a0 m) ∧
        A.toPhysicalChart.faraday=actualCoordinatePull A.inverseChart
          (H.normActualSamePhysicalPreharmonicRestFaraday a a0 m) ∧
        A.toPhysicalChart.electric=H.normOriginalSameRestPotential p a a0 m ∘ A.inverseChart ∧
        A.toPhysicalChart.magnetic=H.normOriginalSameRestPotential q a a0 m ∘ A.inverseChart ∧
        A.toPhysicalChart.orientation=P.σ ∧
        (∀ z:SpaceTimeModel,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z) ∧
        (∀ z:SpaceTimeModel,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z) ∧
        (∀ z:SpaceTimeModel,∀s:ℝ,A.inverseChart (z+s • eAxis 0)=A.inverseChart z+s • eAxis 0) ∧
        (∀ z:SpaceTimeModel,normOriginalRestDensitySpatialCL (A.inverseChart z)+
          normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL (A.inverseChart z))=
            normOriginalRestDensitySpatialCL z) ∧
        (∀ z∈V,∀p₀:M,
          H.normTailPhysicalPoint ((normOriginalRestActualFourFrame a a0 m).symm (A.inverseChart z))∈
            (extChartAt STModel p₀).source→
          A.toPhysicalChart.orientation=H.normActualPreharmonicAmbientOrientation o p₀ a a0 m (A.inverseChart z)) ∧
        o=Q₀.o ∧ p=Q₀.a ∧ q=Q₀.b := by
  obtain ⟨a,a0,m,T,TH,W,E⟩ := H.norm_actual_original_preharmonic_rest_metric_two_jets
  obtain ⟨R₀,R₀T,o,p,q,DP,DQ,PQ,Small,N,NG,NF,NP,NQ,Sg,ho,hp,hq⟩ :=
    H.norm_actual_preharmonic_fields_read_the_exact_original_ernst_record Q₀ a a0 m T
  let β:=H.selectedEnd.exponent
  have β0 : 0<β := H.selectedEnd.af.1
  let δ:=min (β/2) (1/2)
  have δ0 : 0<δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have δβ : δ<β := (min_le_left _ _).trans_lt (by linarith)
  let G:=H.normActualSamePhysicalPreharmonicRestSpatial a a0 m
  have E₀ (z:SpaceTimeModel) (Z:R₀<‖normOriginalRestDensitySpatialCL z‖) :
      N.g z=G (normOriginalRestDensitySpatialCL z) := by
    rw [NG]
    exact E z (R₀T.trans_lt Z)
  have D (y:SpaceModel) (Y:R₀<‖y‖) :
      normOriginalRestDensityTimeZero y∈normActualRestPhysicalFarCoordinates R₀ := by
    change R₀<‖normOriginalRestDensitySpatialCL (normOriginalRestDensityTimeZero y)‖
    rwa [norm_actual_original_density_timeZero_reads_same_X]
  have GS (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>G y i j) {x:SpaceModel|R₀<‖x‖} := by
    have P := (N.gSmooth i j).comp norm_actual_original_density_timeZero_smooth.contDiffOn D
    apply P.congr
    intro y Y
    have Z := E₀ (normOriginalRestDensityTimeZero y) (D y Y)
    rw [norm_actual_original_density_timeZero_reads_same_X] at Z
    exact (congrArg (fun C:FourMatrix=>C i j) Z).symm
  have W₀ (i j:Ix4) : ∃K≥0,NormActualRelativeEndTwoJet (fun y=>G y i j)
      (originalRestFlatMetric i j) {x:SpaceModel|R₀<‖x‖} β K := by
    obtain ⟨K,K0,L⟩ := W i j
    exact ⟨K,K0,fun x X=>L x (R₀T.trans_lt X)⟩
  obtain ⟨R,RR,c,V,u,η,η0,SmallPrice,Prices,Far,I,Inv₁,Inv₂,Invt,Invs,P,Pg,PF,Pa,Pb,Pσ,A,AC,AI,
    Ag,AF,Ae,Am,Ao⟩ :=
    norm_actual_original_smooth_preharmonic_rest_produces_same_harmonic_chart_with_global_inverse
      G R₀ β δ (1/2) δ0 δ1 δβ (by norm_num) (by norm_num) N GS W₀ E₀
  refine ⟨a,a0,m,δ,δ0,δ1,δβ,min_le_left _ _,o,p,q,DP,DQ,PQ,Small,T,TH,W,E,R,TH.trans (R₀T.trans RR.le),c,V,u,η,η0,SmallPrice,
    Prices,Far,P,A,Pg.trans NG,PF.trans NF,Pa.trans NP,Pb.trans NQ,AC,?_⟩
  have Aori : A.toPhysicalChart.orientation=P.σ := Ao.trans Pσ.symm
  refine ⟨?_,?_,?_,?_,Aori,?_,?_,?_,?_,?_,ho,hp,hq⟩
  · simpa only [AI,NG] using Ag
  · simpa only [AI,NF] using AF
  · simpa only [AI,NP] using Ae
  · simpa only [AI,NQ] using Am
  · simpa only [AI] using Inv₁
  · simpa only [AI] using Inv₂
  · simpa only [AI] using Invt
  · simpa only [AI] using Invs
  · intro z Z p₀ hz
    have XX := A.inverse_maps Z
    have X₀ : A.inverseChart z∈normActualRestPhysicalFarCoordinates R₀ := by
      change R₀<‖normOriginalRestDensitySpatialCL (A.inverseChart z)‖
      exact RR.trans XX
    exact Aori.trans (Pσ.trans (Sg _ X₀ p₀ hz))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_original_harmonic_chart_keeps_the_exact_ernst_orientation_and_both_Maxwell_potentials
