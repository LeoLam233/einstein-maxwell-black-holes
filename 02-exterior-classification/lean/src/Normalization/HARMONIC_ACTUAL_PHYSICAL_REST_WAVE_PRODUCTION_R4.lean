import TOD2_NORM_HARMONIC_ACTUAL_FIXED_WHOLE_ANCHORED_INVERSE
import TOD2_NORM_HARMONIC_ACTUAL_CUT_DENSITY_SOLVES_FOUR_WAVES_R6
import TOD2_NORM_HARMONIC_ACTUAL_TRUE_DENSITY_END_WORDS_R6
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_DENSITY_OWN_REGULARITY_R5

/-! In a physical preharmonic stationary rest chart, the original
metric's two jets alone supply the four harmonic coordinate
corrections with arbitrarily small simultaneous first/two-jet
constants. All four equations read the same original metric. -/
namespace EMClassification
open Set Filter Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2000000 in
theorem norm_actual_original_preharmonic_rest_produces_four_scalar_waves
    (g:Cov2) (G:SpaceModel→Matrix Ix4 Ix4 ℝ) (R₀ β δ α η:ℝ)
    (δ0:0<δ) (δ1:δ<1) (βδ:δ<β) (α0:0<α) (α1:α<1) (η0:0<η)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>G y i j) {x:SpaceModel|R₀<‖x‖})
    (W:∀i j:Ix4,∃A≥0,NormActualRelativeEndTwoJet (fun y=>G y i j) (originalRestFlatMetric i j)
      {x:SpaceModel|R₀<‖x‖} β A)
    (same:∀z:SpaceTimeModel,R₀<‖normOriginalRestDensitySpatialCL z‖→
      g z=G (normOriginalRestDensitySpatialCL z)) :
    ∃R≥1,R₀<R ∧ ∃u:Ix4→SpaceModel→ℝ,∀k,
      ContDiff ℝ 2 (u k) ∧ u k 0=0 ∧
      (∀z:SpaceTimeModel,2*R<‖normOriginalRestDensitySpatialCL z‖→
        normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k (u k)) z=0) ∧
      (∀j:Ix3,NormHarmonicSourcePrice δ α η (graphDir (endUnitAxis j) (u k))) ∧
      ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) α η
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u k))) := by
  obtain ⟨K,K0,P⟩ := norm_actual_harmonic_fixed_whole_anchored_inverse δ α δ0 δ1 α0 α1
  have β0 : 0<β := δ0.trans βδ
  obtain ⟨R,Rold,neg,D⟩ := norm_actual_written_original_rest_density_relative_end_two_jets G R₀ β β0 W
  let O := {x:SpaceModel|R<‖x‖}
  let A := normActualWrittenLorentzDensity G
  obtain ⟨H,HH⟩ : ∃ H:(Ix4×Ix4)→ℝ,∀ij,
      0≤H ij ∧ NormActualRelativeEndTwoJet (fun y=>A y ij.1 ij.2) (originalRestFlatMetric ij.1 ij.2)
        O β (H ij) := by
    choose H HH using (fun ij:Ix4×Ix4=>D ij.1 ij.2)
    exact ⟨H,HH⟩
  let C:=∑ij:Ix4×Ix4,H ij
  have C0 : 0≤C := Finset.sum_nonneg (fun ij _=>(HH ij).1)
  have JC (i j:Ix4) : H (i,j)≤C :=
    Finset.single_le_sum (fun ij (_:ij∈(Finset.univ:Finset (Ix4×Ix4)))=>(HH ij).1) (Finset.mem_univ (i,j))
  have Weak (i j:Ix4) : NormActualRelativeEndTwoJet (fun y=>A y i j) (originalRestFlatMetric i j) O β C := by
    intro x X
    let ρ:=normHarmonicRadius x
    have hx := (norm_harmonic_radius_positive x).le
    have V := (HH (i,j)).2 x X
    exact ⟨V.reg,V.value.trans (mul_le_mul_of_nonneg_right (JC i j) (Real.rpow_nonneg hx _)),
      fun k=>(V.first k).trans (mul_le_mul_of_nonneg_right (JC i j) (Real.rpow_nonneg hx _)),
      fun k l=>(V.second k l).trans (mul_le_mul_of_nonneg_right (JC i j) (Real.rpow_nonneg hx _))⟩
  let L:=min η 1
  have L0 : 0<L := lt_min η0 zero_lt_one
  let E:=L/(1+48*K)
  have EK0 : 0<1+48*K := by positivity
  have E0 : 0<E := div_pos L0 EK0
  have Eeq : E*(1+48*K)=L := div_mul_cancel₀ L EK0.ne'
  have EL : 48*E*K≤L := by nlinarith only [Eeq,E0.le]
  have small : 24*E*K<1 := by linarith only [EL,min_le_right η (1:ℝ)]
  let B:=E/(1-24*E*K)
  have BB : 0≤B := div_nonneg E0.le (sub_pos.mpr small).le
  have B2 : B≤2*E := by
    unfold B
    apply (div_le_iff₀ (sub_pos.mpr small)).2
    have h : (1/2:ℝ)≤1-24*E*K := by linarith only [EL,min_le_right η (1:ℝ)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤2*E by positivity)]
  have Kη : K*B≤η := by
    have Q := mul_le_mul_of_nonneg_left B2 K0
    have E0K : 0≤E*K := mul_nonneg E0.le K0
    exact (Q.trans (by nlinarith only [EL,E0K])).trans (min_le_left η (1:ℝ))
  have J (z:SpaceTimeModel) (Z:R<‖normOriginalRestDensitySpatialCL z‖) (i j:Ix4) :
      originalHarmonicDensityInverse g z i j=A (normOriginalRestDensitySpatialCL z) i j :=
    norm_actual_physical_density_on_original_stationary_sweep g G O neg
      (fun z Z=>same z (Rold.trans_lt Z)) z Z i j
  obtain ⟨T,T1,TR,f,F⟩ := norm_actual_same_density_small_cut_solves_four_written_waves g A
    originalRestFlatMetric R β δ α C K E δ0 δ1 α0 α1.le βδ C0 K0 E0 small
    (fun i j=>norm_actual_same_physical_cofactor_density_smooth G O (fun a b=>(S a b).mono
      (fun _ X=>Rold.trans_lt X)) neg i j)
    Weak norm_actual_original_rest_flat_density_spatial_slots J P
  refine ⟨T,T1,Rold.trans_lt TR,(fun k=>normActualHarmonicAnchoredNewton (f k)),fun k=>?_⟩
  obtain ⟨_,cu,u0,eq,dd,hh⟩ := F k
  exact ⟨cu,u0,eq,fun j=>norm_actual_harmonic_source_price_enlarge _ _ _ _ _ Kη (dd j),
    fun j l=>norm_actual_harmonic_source_price_enlarge _ _ _ _ _ Kη (hh j l)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_original_preharmonic_rest_produces_four_scalar_waves
