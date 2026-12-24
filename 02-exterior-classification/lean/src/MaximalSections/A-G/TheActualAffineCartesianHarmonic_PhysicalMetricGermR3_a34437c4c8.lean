import C30RTod5TheOriginalTrueUnequalClockHarmonicLogarithmicNormalizationHasBothGenuineMetricGermsAndExactSpatialInverseR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5TrueAffineHarmonicCartesianRoom (q:V)(ε ν:ℝ)(z:E):E :=
  actualAxisRepack.symm (ε*ν*(actualAxisRepack z).1,q+ε • (actualAxisRepack z).2)

def c30rTod5TrueAffineHarmonicCartesianRoomInverse (q:V)(ε ν:ℝ)(z:E):E :=
  actualAxisRepack.symm ((actualAxisRepack z).1/(ε*ν),ε⁻¹ • ((actualAxisRepack z).2-q))

theorem c30rTod5_the_literal_affine_cartesian_room_is_smooth_in_both_directions_with_its_true_time_and_space_differentials
    (q:V)(ε ν:ℝ)(ep:ε≠0)(np:ν≠0):
    let F:=c30rTod5TrueAffineHarmonicCartesianRoom q ε ν
    let I:=c30rTod5TrueAffineHarmonicCartesianRoomInverse q ε ν
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ I ∧ (∀z,I (F z)=z) ∧ (∀z,F (I z)=z) ∧
    ∀z u i,fderiv ℝ F z u i=ε*c30rTod5CartesianClockMultiplier ν i*u i:=by
  intro F I
  let t:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
  let x:E→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
  have ts:ContDiff ℝ ∞ t:=t.contDiff
  have xs:ContDiff ℝ ∞ x:=x.contDiff
  have Fs:ContDiff ℝ ∞ F:=actualAxisRepack.symm.contDiff.comp
    (((contDiff_const.mul ts) : ContDiff ℝ ∞ (fun w:E=>ε*ν*t w)).prodMk (contDiff_const.add (xs.const_smul ε)))
  have Is:ContDiff ℝ ∞ I:=actualAxisRepack.symm.contDiff.comp
    ((ts.div_const (ε*ν)).prodMk ((xs.sub contDiff_const).const_smul ε⁻¹))
  refine ⟨Fs,Is,?_,?_,?_⟩
  · intro z
    unfold I F c30rTod5TrueAffineHarmonicCartesianRoom c30rTod5TrueAffineHarmonicCartesianRoomInverse
    rw [actualAxisRepack.apply_symm_apply]
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    apply Prod.ext
    · change ε*ν*(actualAxisRepack z).1/(ε*ν)=(actualAxisRepack z).1
      field_simp
    · change ε⁻¹ • (q+ε • (actualAxisRepack z).2-q)=(actualAxisRepack z).2
      rw [add_comm q,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ep,one_smul]
  · intro z
    unfold I F c30rTod5TrueAffineHarmonicCartesianRoom c30rTod5TrueAffineHarmonicCartesianRoomInverse
    rw [actualAxisRepack.apply_symm_apply]
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    apply Prod.ext
    · change ε*ν*((actualAxisRepack z).1/(ε*ν))=(actualAxisRepack z).1
      field_simp
    · change q+ε • (ε⁻¹ • ((actualAxisRepack z).2-q))=(actualAxisRepack z).2
      rw [smul_smul,mul_inv_cancel₀ ep,one_smul,add_comm q,sub_add_cancel]
  · intro z u i
    let J:=actualAxisRepack.symm.toContinuousLinearMap.comp (((ε*ν) • t).prod (ε • x))
    have h₁:HasFDerivAt (fun w:E=>ε*ν*t w) ((ε*ν) • t) z:=t.hasFDerivAt.const_mul _
    have h₂:HasFDerivAt (fun w:E=>q+ε • x w) (ε • x) z:=by
      have dx:HasFDerivAt (⇑x) x z:=x.hasFDerivAt
      simpa only [Pi.smul_apply,zero_add] using (dx.const_smul ε).const_add q
    have h:HasFDerivAt F J z:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp z (h₁.prodMk h₂)
    rw [h.fderiv]
    have eq:J u=actualAxisRepack.symm (ε*ν*u 0,ε • (actualAxisRepack u).2):=rfl
    rw [eq]
    fin_cases i <;> simp [c30rTod5CartesianClockMultiplier] <;> rfl

/-- Constant physical metric units and the actual separate time ruler of the
same harmonic chart give a full stationary Cartesian isometry germ. -/
theorem c30rTod5_the_actual_affine_cartesian_harmonic_normalization_is_a_true_metric_germ_in_both_directions
    (B:V→Mat)(q:V)(ε ν ℓ:ℝ)(ep:0<ε)(np:0<ν)(z:E):
    let F:=c30rTod5TrueAffineHarmonicCartesianRoom q ε ν
    let I:=c30rTod5TrueAffineHarmonicCartesianRoomInverse q ε ν
    let G:Cov2:=fun w=>(ℓ/ε)^2 • B (actualAxisRepack w).2
    let a:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let H:Cov2:=fun w i j=>a i*a j*B (q+ε • (actualAxisRepack w).2) i j
    WrittenIsometryAt H G F z ∧ WrittenIsometryAt G H I (F z):=by
  intro F I G a H
  obtain ⟨Fs,Is,if₀,fi₀,d⟩:=c30rTod5_the_literal_affine_cartesian_room_is_smooth_in_both_directions_with_its_true_time_and_space_differentials q ε ν ep.ne' np.ne'
  have room(x u v:E):immersionMetric G F x u v=chartB H x u v:=by
    change chartB G (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)=chartB H x u v
    rw [chartB_eval,chartB_eval]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((ℓ/ε)^2*B (actualAxisRepack (F x)).2 i j)*(fderiv ℝ F x u i*fderiv ℝ F x v j)=_
    have sx:(actualAxisRepack (F x)).2=q+ε • (actualAxisRepack x).2:=
      congrArg Prod.snd (actualAxisRepack.apply_symm_apply _)
    rw [sx,d x u i,d x v j]
    unfold H a
    field_simp [ep.ne'] <;> ring
  have W:WrittenIsometryAt H G F z:=⟨Fs.contDiffAt.of_le (by simp),Eventually.of_forall room⟩
  exact ⟨W,c30rTod5_the_true_local_inverse_of_a_physical_written_isometry_carries_its_entire_original_metric_germ
    H G F I z W (Is.contDiffAt.of_le (by simp)) (if₀ z) (Eventually.of_forall fi₀)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_affine_cartesian_room_is_smooth_in_both_directions_with_its_true_time_and_space_differentials
#print axioms EMClassification.Tod4.c30rTod5_the_actual_affine_cartesian_harmonic_normalization_is_a_true_metric_germ_in_both_directions
