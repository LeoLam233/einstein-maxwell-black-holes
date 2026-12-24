import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_WAVE_PRODUCTION_R4
import TOD2_NORM_HARMONIC_ACTUAL_TRUE_DENSITY_SMOOTH_CORRECTIONS_R4

/-! Interior smoothing of the very four globally constructed
corrections, with their original jet price retained. The common
larger radius ensures ellipticity of the literal physical density. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2400000 in
theorem norm_actual_original_preharmonic_rest_produces_same_four_smooth_scalar_waves
    (g:Cov2) (G:SpaceModel→Matrix Ix4 Ix4 ℝ) (R₀ β δ α η:ℝ)
    (δ0:0<δ) (δ1:δ<1) (βδ:δ<β) (α0:0<α) (α1:α<1) (η0:0<η)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>G y i j) {x:SpaceModel|R₀<‖x‖})
    (W:∀i j:Ix4,∃A≥0,NormActualRelativeEndTwoJet (fun y=>G y i j) (originalRestFlatMetric i j)
      {x:SpaceModel|R₀<‖x‖} β A)
    (Sym:∀y:SpaceModel,R₀<‖y‖→(G y).transpose=G y)
    (same:∀z:SpaceTimeModel,R₀<‖normOriginalRestDensitySpatialCL z‖→
      g z=G (normOriginalRestDensitySpatialCL z)) :
    ∃R≥1,R₀<R ∧ ∃u:Ix4→SpaceModel→ℝ,∀k,
      ContDiff ℝ 2 (u k) ∧ u k 0=0 ∧
      ContDiffOn ℝ ∞ (u k) {x:SpaceModel|R<‖x‖} ∧
      (∀z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL z‖→
        normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k (u k)) z=0) ∧
      (∀j:Ix3,NormHarmonicSourcePrice δ α η (graphDir (endUnitAxis j) (u k))) ∧
      ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) α η
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u k))) := by
  obtain ⟨R,R1,Rold,u,U⟩ := norm_actual_original_preharmonic_rest_produces_four_scalar_waves
    g G R₀ β δ α η δ0 δ1 βδ α0 α1 η0 S W same
  have β0 := δ0.trans βδ
  obtain ⟨D,Dold,Neg,DD⟩ := norm_actual_written_original_rest_density_relative_end_two_jets G R₀ β β0 W
  choose A AA using fun i:Ix3=>fun j:Ix3=>DD i.succ j.succ
  let C:=∑ij:Ix3×Ix3,A ij.1 ij.2
  have C0 : 0≤C := Finset.sum_nonneg (fun ij _=>(AA ij.1 ij.2).1)
  have L (i j:Ix3) : A i j≤C :=
    Finset.single_le_sum (fun iz (_:iz∈(Finset.univ:Finset (Ix3×Ix3)))=>(AA iz.1 iz.2).1)
      (Finset.mem_univ (i,j))
  have S₀ : Tendsto (fun r:ℝ=>C*r^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop β0).const_mul C
  obtain ⟨N,WN⟩ := eventually_atTop.mp (S₀.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/6)))
  let T:=max (max D N) (2*R)
  have R2 : R≤2*R := by linarith only [R1]
  have RT : 2*R≤T := le_max_right _ _
  have DT : D≤T := (le_max_left _ _).trans (le_max_left _ _)
  have NT : N≤T := (le_max_right _ _).trans (le_max_left _ _)
  have T1 : 1≤T := R1.trans (R2.trans RT)
  have OT : R₀<T := Rold.trans_le (R2.trans RT)
  let O : TopologicalSpace.Opens SpaceModel :=
    ⟨{x:SpaceModel|T<‖x‖},isOpen_lt continuous_const continuous_norm⟩
  let B:=normActualWrittenLorentzDensity G
  have NR (x:SpaceModel) (X:x∈O) : (G x).det<0 := Neg x (DT.trans_lt X)
  have DS (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>B y i j) O :=
    norm_actual_same_physical_cofactor_density_smooth G O (fun a b=>(S a b).mono
      (fun _ V=>OT.trans V)) NR i j
  have BE (x:SpaceModel) (X:x∈O) (i j:Ix3) : B x i.succ j.succ=B x j.succ i.succ := by
    unfold B normActualWrittenLorentzDensity
    have E := congrArg Matrix.adjugate (Sym x (OT.trans X))
    rw [←Matrix.adjugate_transpose] at E
    exact congrArg (fun m:Matrix Ix4 Ix4 ℝ=> -(Real.sqrt (-(G x).det))⁻¹*m j.succ i.succ) E
  have BC (x:SpaceModel) (X:x∈O) (i j:Ix3) : |B x i.succ j.succ-(if i=j then 1 else 0)|≤1/6 := by
    have K := ((AA i j).2 x (DT.trans_lt X)).value
    rw [norm_actual_original_rest_flat_density_spatial_slots] at K
    refine K.trans ((mul_le_mul_of_nonneg_right (L i j) (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)).trans ?_)
    have X' : T<‖x‖ := X
    exact (WN (normHarmonicRadius x) (by unfold normHarmonicRadius; linarith only [X',NT])).le
  have J (z:SpaceTimeModel) (Z:normOriginalRestDensitySpatialCL z∈O) (i j:Ix4) :
      originalHarmonicDensityInverse g z i j=B (normOriginalRestDensitySpatialCL z) i j :=
    norm_actual_physical_density_on_original_stationary_sweep g G O NR
      (fun z X=>same z (OT.trans X)) z Z i j
  refine ⟨T,T1,OT,u,fun k=>?_⟩
  obtain ⟨C2,U0,Wave,Price,Price2⟩ := U k
  have Q (z:SpaceTimeModel) (Z:T<‖normOriginalRestDensitySpatialCL z‖) :
      normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k (u k)) z=0 :=
    Wave z (RT.trans_lt Z)
  have N4 (z:SpaceTimeModel) (Z:normOriginalRestDensitySpatialCL z∈O) : (g z).det<0 := by
    rw [same z (OT.trans Z)]
    exact NR _ Z
  have Sm : ContDiffOn ℝ ∞ (u k) O :=
    norm_original_actual_solved_native_four_waves_are_smooth_on_same_end g B O DS BE BC N4 J (u k) k C2 Q
  exact ⟨C2,U0,Sm,Q,Price,Price2⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_original_preharmonic_rest_produces_same_four_smooth_scalar_waves

