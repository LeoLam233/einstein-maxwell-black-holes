import TOD2_NORM_HARMONIC_ACTUAL_TRUE_NATIVE_C1_SOURCE_R6
import TOD2_NORM_HARMONIC_ACTUAL_COMMON_SMALL_CUT_R5
import TOD2_NORM_HARMONIC_ACTUAL_ALL_FOUR_DENSITY_WAVES_R4

/-! A single actual stationary physical density produces the same
four harmonic coordinate corrections. Both the zeroth time-coordinate
drift and three spatial drifts are the derivatives of that density,
not additional prescribed data. -/
namespace EMClassification
open Set Filter Tod4 TopologicalSpace
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1600000 in
theorem norm_actual_same_density_small_cut_solves_four_written_waves
    (g:Cov2) (D:SpaceModel→Matrix Ix4 Ix4 ℝ) (D₀:Matrix Ix4 Ix4 ℝ)
    (R₀ β δ α C K E:ℝ)
    (δ0:0<δ) (δ1:δ<1) (α0:0<α) (α1:α≤1)
    (βδ:δ<β) (C0:0≤C) (K0:0≤K) (E0:0<E)
    (EK:24*E*K<1)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>D y i j) {x:SpaceModel|R₀<‖x‖})
    (W:∀i j:Ix4,NormActualRelativeEndTwoJet (fun y=>D y i j) (D₀ i j)
      {x:SpaceModel|R₀<‖x‖} β C)
    (I:∀i j:Ix3,D₀ i.succ j.succ=(if i=j then 1 else 0))
    (J:∀ z:SpaceTimeModel,R₀<‖normOriginalRestDensitySpatialCL z‖→
      ∀i j,originalHarmonicDensityInverse g z i j=D (normOriginalRestDensitySpatialCL z) i j)
    (P:NormActualHarmonicAnchoredInversePrice δ α K) :
    ∃ R:ℝ,1≤R ∧ R₀<R ∧ ∃ f:Ix4→SpaceModel→ℝ,∀k,
      let u:=normActualHarmonicAnchoredNewton (f k)
      let B:=E/(1-24*E*K)
      NormHarmonicSourcePrice (1+δ) α B (f k) ∧ ContDiff ℝ 2 u ∧ u 0=0 ∧
      (∀z:SpaceTimeModel,2*R<‖normOriginalRestDensitySpatialCL z‖→
        normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k u) z=0) ∧
      (∀ j:Ix3,NormHarmonicSourcePrice δ α (K*B) (graphDir (endUnitAxis j) u)) ∧
      ∀ j l:Ix3,NormHarmonicSourcePrice (1+δ) α (K*B)
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) u)) := by
  let O : Opens SpaceModel := ⟨{x:SpaceModel|R₀<‖x‖},isOpen_lt continuous_const continuous_norm⟩
  let M := 1+∑k:Ix3,‖normActualEuclideanAxisProjection k‖
  have M1 : 1≤M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>norm_nonneg _)
  have CM : 0≤C*M := mul_nonneg C0 (zero_le_one.trans M1)
  let a := normOriginalStationaryFluxSecond D
  let b := normOriginalStationaryFluxDrift D
  obtain ⟨Sa,Sb⟩ := norm_actual_original_density_produces_native_zeroth_and_all_drift D D₀ O β C C0 S W I
  let L := Sum (Ix3×Ix3) Ix4
  let h : L→SpaceModel→ℝ := Sum.elim (fun i=>fun y=>a y i.1 i.2) (fun j=>fun y=>b y j)
  let p : L→ℝ := Sum.elim (fun _=>0) (fun _=>1+δ)
  let A:=3*C*M
  have aA : C*M≤A := by
    have H : A=3*(C*M) := by unfold A;ring
    rw [H]
    linarith only [CM]
  have A0 : 0≤A := CM.trans aA
  have p0 (i:L) : 0≤p i := by cases i <;> dsimp [p] <;> linarith only [δ0]
  have p2 (i:L) : p i≤2 := by cases i <;> dsimp [p] <;> linarith only [δ1]
  have HS (i:L) : ContDiffOn ℝ ∞ (h i) O := by
    cases i with
    | inl ij => exact (Sa ij.1 ij.2).1
    | inr j => exact (Sb j).1
  have mono (x:SpaceModel) (c s t:ℝ) (hC:0≤c) (hc:c≤A) (ht:s≤t) :
      c*normHarmonicRadius x^s≤A*normHarmonicRadius x^t :=
    mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le (by unfold normHarmonicRadius; linarith [norm_nonneg x]) ht)
      (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _) A0
  have HV (i:L) (x:SpaceModel) (X:x∈O) :
      |h i x|≤A*normHarmonicRadius x^(-p i-(β-δ)) := by
    cases i with
    | inl ij =>
      exact ((Sa ij.1 ij.2).2 x X).1.trans (mono x (C*M) _ _ CM aA
        (by change -(β:ℝ)≤ -(0:ℝ)-(β-δ);linarith only [δ0]))
    | inr j =>
      exact ((Sb j).2 x X).1.trans (mono x A _ _ A0 le_rfl
        (by change -(1+β)≤ -(1+δ)-(β-δ);linarith))
  have HD (i:L) (x:SpaceModel) (X:x∈O) :
      ‖fderiv ℝ (h i) x‖≤A*normHarmonicRadius x^(-p i-(β-δ)-1) := by
    cases i with
    | inl ij =>
      exact ((Sa ij.1 ij.2).2 x X).2.trans (mono x (C*M) _ _ CM aA
        (by change -β-1≤ -(0:ℝ)-(β-δ)-1;linarith only [δ0]))
    | inr j =>
      exact ((Sb j).2 x X).2.trans (mono x A _ _ A0 le_rfl
        (by change -(1+β)-1≤ -(1+δ)-(β-δ)-1;linarith))
  obtain ⟨R,R1,Rold, Cut⟩ := norm_actual_harmonic_common_cut_arbitrarily_small
    h p R₀ (β-δ) α A E (sub_pos.2 βδ) α0 α1 A0 E0 p0 p2 HS HV HD
  let c := fun i:L=>normActualHarmonicExteriorCoefficient normActualHarmonicFixedBump (h i) R
  let a' := fun x (i j:Ix3)=>c (Sum.inl (i,j)) x
  let b' := fun x (j:Ix3)=>c (Sum.inr j.succ) x
  let f' := fun k:Ix4=>fun x=> -c (Sum.inr k) x
  have sf (k:Ix4) : NormHarmonicSourcePrice (1+δ) α E (f' k) := by
    have H : NormHarmonicSourcePrice (1+δ) α E (c (Sum.inr k)) := (Cut (Sum.inr k)).2.1
    exact norm_actual_harmonic_weighted_source_neg _ _ _ _ H
  have bb (j:Ix3) : NormHarmonicSourcePrice 1 α E (fun x=>b' x j) := by
    have H : NormHarmonicSourcePrice (1+δ) α E (fun x=>b' x j) := (Cut (Sum.inr j.succ)).2.1
    have R1' (x:SpaceModel) : 1≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith [norm_nonneg x]
    have ex : -(1+δ)≤ -(1:ℝ) := by linarith only [δ0]
    refine ⟨fun x=>(H.1 x).trans ?_,fun x y=>(H.2 x y).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (R1' x) ex) E0.le
    · unfold normHarmonicPairPower
      have t : 1≤min (normHarmonicRadius x) (normHarmonicRadius y) := le_min (R1' x) (R1' y)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le t ex) ?_) E0.le
      exact le_min zero_le_one (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (zero_le_one.trans t)) _)
  obtain ⟨f,F⟩ := norm_actual_same_native_four_linear_wave_corrections a' b' f'
    δ α K E E δ0 δ1 α0 K0 E0.le E0.le EK
    (fun i j=>(Cut (Sum.inl (i,j))).2.1) bb sf P
  · refine ⟨R,R1,Rold,f,fun k=>?_⟩
    obtain ⟨Λ,U,Z,Q,G,H⟩ := F k
    refine ⟨Λ,U,Z,?_,G,H⟩
    intro z X
    let x:=normOriginalRestDensitySpatialCL z
    have X0 : x∈O := by
      change R₀<‖x‖
      have : 2*R<‖x‖ := X
      linarith
    have Eg : ∀ᶠ w in 𝓝 z,∀i j,originalHarmonicDensityInverse g w i j=
        D (normOriginalRestDensitySpatialCL w) i j := by
      have pre : IsOpen {w:SpaceTimeModel|R₀<‖normOriginalRestDensitySpatialCL w‖} :=
        isOpen_lt continuous_const normOriginalRestDensitySpatialCL.continuous.norm
      exact (show ∀ᶠ w in 𝓝 z,R₀<‖normOriginalRestDensitySpatialCL w‖ from pre.mem_nhds X0).mono (fun w H=>J w H)
    have Pa (i j:Ix3) : a' x i j=a x i j := (Cut (Sum.inl (i,j))).2.2 x X
    have Pb (j:Ix3) : b' x j=b x j.succ := (Cut (Sum.inr j.succ)).2.2 x X
    have Pc : f' k x= -b x k := congrArg Neg.neg ((Cut (Sum.inr k)).2.2 x X)
    let u := normActualHarmonicAnchoredNewton (f k)
    have Rhs := Q x
    change graphNewtonScalarLaplace u x+normOriginalHarmonicPerturbation a' b' u x=f' k x at Rhs
    rw [Pc] at Rhs
    unfold normOriginalHarmonicPerturbation at Rhs
    simp_rw [Pa,Pb] at Rhs
    rw [norm_original_actual_stationary_corrected_four_wave_eq g D u z k U Eg
      (fun i j=>((S i j x X0).contDiffAt (O.isOpen.mem_nhds X0)).differentiableAt (by simp))]
    change (chartVolumeDensity g z)⁻¹*(b x k+graphNewtonScalarLaplace u x+
      normOriginalHarmonicPerturbation a (fun y j=>b y j.succ) u x)=0
    have H0 : b x k+graphNewtonScalarLaplace u x+
        normOriginalHarmonicPerturbation a (fun y j=>b y j.succ) u x=0 := by
      unfold normOriginalHarmonicPerturbation
      linarith only [Rhs]
    rw [H0,mul_zero]

end
end EMClassification
#print axioms EMClassification.norm_actual_same_density_small_cut_solves_four_written_waves
