import TOD2_REALIZATION_ACTUAL_SHIFTED_RECIPROCAL_RADIUS_CARTESIAN_AF_JETS_R3
import TOD2_REALIZATION_MP_ACTUAL_MASS_MONOPOLE_FALLOFF_R3

/-! The same finite MP harmonic function, read in the actual
Euclidean labels, is smooth on one cofinal tail and its full
operator-norm Frechet words have the true radial powers. -/
namespace EMClassification.MPCenters
open Set Function Filter ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
variable {k:ℕ}

def mpActualEuclideanCenter (P:MPCenters k) (i:Fin k) : SpaceModel:=WithLp.toLp 2 (P.center i)

def mpActualEuclideanTailThreshold (P:MPCenters k) : ℝ:=
  1+∑i:Fin k,(2*‖P.mpActualEuclideanCenter i‖+1)

def mpActualSameEuclideanHarmonicDeviation (P:MPCenters k) (x:SpaceModel) : ℝ:=
  ∑i:Fin k,P.mass i*‖x-P.mpActualEuclideanCenter i‖⁻¹

theorem mp_actual_Euclidean_label_exactly_reads_same_original_harmonic
    (P:MPCenters k) (x:SpaceModel) :
    P.actualMPAmbientH (WithLp.ofLp x)=1+P.mpActualSameEuclideanHarmonicDeviation x := by
  unfold actualMPAmbientH mpActualSameEuclideanHarmonicDeviation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]
  congr 2
  unfold mpActualAmbientRadius
  rw [EuclideanSpace.norm_eq]
  congr 1
  unfold spatialDot
  apply Finset.sum_congr rfl
  intro j _
  change (x j-P.center i j)*(x j-P.center i j)=‖x j-P.center i j‖^2
  rw [Real.norm_eq_abs,sq_abs,pow_two]

theorem mp_actual_Euclidean_harmonic_deviation_far_bounds_all_words
    (P:MPCenters k) :
    let R:=P.mpActualEuclideanTailThreshold
    0<R∧
    ContDiffOn ℝ ∞ P.mpActualSameEuclideanHarmonicDeviation {x|R<‖x‖}∧
      ∀n:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→
        ‖iteratedFDeriv ℝ n P.mpActualSameEuclideanHarmonicDeviation x‖≤C/‖x‖^(n+1) := by
  intro R
  have R₀ : 0<R:=by
    unfold R mpActualEuclideanTailThreshold
    positivity
  have cR (i:Fin k) : 2*‖P.mpActualEuclideanCenter i‖+1≤R := by
    unfold R mpActualEuclideanTailThreshold
    have J := Finset.single_le_sum (f:=fun i:Fin k=>2*‖P.mpActualEuclideanCenter i‖+1)
      (fun _ _=>by positivity) (Finset.mem_univ i)
    linarith only [J]
  let W:=fun i:Fin k=>fun x:SpaceModel=>‖x-P.mpActualEuclideanCenter i‖⁻¹
  let V:=fun i:Fin k=>fun x:SpaceModel=>P.mass i*W i x
  have C (x:SpaceModel) (X:R<‖x‖) (i:Fin k):ContDiffAt ℝ ∞ (W i) x := by
    let g:=fun y:SpaceModel=>y-P.mpActualEuclideanCenter i
    have J : ContDiff ℝ ∞ g:=contDiff_id.sub contDiff_const
    have E: g x≠0 := by
      intro h
      have A:x=P.mpActualEuclideanCenter i:=sub_eq_zero.mp h
      have d:= (cR i).trans_lt X
      rw [A] at d
      nlinarith only [d,norm_nonneg (P.mpActualEuclideanCenter i)]
    have T:ContDiffAt ℝ ∞ (fun z:SpaceModel=>‖z‖⁻¹) (g x) := by
      rw [show (fun z:SpaceModel=>‖z‖⁻¹)=(fun _=> (1:ℝ))/norm by funext z;exact (one_div ‖z‖).symm]
      exact contDiffAt_const.div (contDiffAt_norm ℝ E) ((norm_pos_iff.mpr E).ne')
    exact T.comp x J.contDiffAt
  have Cs (x:SpaceModel) (X:R<‖x‖) (i:Fin k):ContDiffAt ℝ ∞ (V i) x:=
    contDiffAt_const.mul (C x X i)
  refine ⟨R₀,?_,?_⟩
  · intro x X
    exact (ContDiffAt.sum (s:=Finset.univ) (fun i _=>Cs x X i)).contDiffWithinAt
  · intro n
    choose b b0 e using (fun i:Fin k=>actual_shifted_reciprocal_Euclidean_radius_weighted_all_jets
      (P.mpActualEuclideanCenter i) n)
    let D:=∑i:Fin k,|P.mass i| * b i
    have D0:0≤D:=Finset.sum_nonneg (fun i _=>mul_nonneg (abs_nonneg _) (b0 i).le)
    refine ⟨D+1,by linarith only [D0],fun x X=>?_⟩
    have A (i:Fin k) : ContDiffAt ℝ n (V i) x:=(Cs x X i).of_le (by simp)
    have G : iteratedFDeriv ℝ n P.mpActualSameEuclideanHarmonicDeviation x=
        ∑i:Fin k,iteratedFDeriv ℝ n (V i) x:=
      iteratedFDeriv_fun_sum_apply (fun i _=>A i)
    have E (i:Fin k):iteratedFDeriv ℝ n (V i) x=
        P.mass i • iteratedFDeriv ℝ n (W i) x :=
      by
        have H : ContDiffAt ℝ n (W i) x:=(C x X i).of_le (by simp)
        have E := iteratedFDeriv_const_smul_apply' (a:=P.mass i) H
        simpa only [V,smul_eq_mul] using E
    rw [G]
    calc
      _≤∑i:Fin k,‖iteratedFDeriv ℝ n (V i) x‖ := norm_sum_le _ _
      _≤∑i:Fin k,(|P.mass i| * b i)/‖x‖^(n+1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [E i,norm_smul,Real.norm_eq_abs,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (e i x ((cR i).trans_lt X)) (abs_nonneg _)
      _=D/‖x‖^(n+1):=by rw [Finset.sum_div]
      _≤(D+1)/‖x‖^(n+1):=div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg (norm_nonneg _) _)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_Euclidean_label_exactly_reads_same_original_harmonic
#print axioms EMClassification.MPCenters.mp_actual_Euclidean_harmonic_deviation_far_bounds_all_words
