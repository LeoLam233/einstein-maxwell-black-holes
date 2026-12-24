import TOD4_GRAPH_ACTUAL_FILLING_COLLAR_MIX_SAME_STATIONARITY_R3

namespace EMClassification.Tod4
open Set ContinuousLinearMap
open scoped Topology
noncomputable section

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

private theorem c30rTod5_actual_endpoint_metric_pays_the_same_ADM_slots
    (J : E≃L[ℝ]E') (c a a' : ℝ) (ha : 0<a) (ha' : 0<a')
    (h : E→L[ℝ]E→L[ℝ]ℝ) (h' : E'→L[ℝ]E'→L[ℝ]ℝ)
    (Z : E) (Z' : E')
    (Hp : ∀ v : E',v≠0→0<h' v v)
    (F : ∀ U V : ℝ×E,filledADMShiftPair (Real.sqrt a') h' Z' 1 (c*U.1,J U.2) (c*V.1,J V.2)=
      filledADMShiftPair (Real.sqrt a) h Z 1 U V) :
    (∀ u v,h' (J u) (J v)=h u v)∧J Z=c • Z'∧a=c^2*a' := by
  have hh (u v : E) : h' (J u) (J v)=h u v := by
    simpa only [filledADMShiftPair,mul_zero,zero_smul,add_zero,neg_zero,zero_add] using
      F ((0:ℝ),u) ((0:ℝ),v)
  have hz (w : E) : h' (c • Z'-J Z) (J w)=0 := by
    have f := F ((1:ℝ),0) ((0:ℝ),w)
    have E₀ : h' (c • Z') (J w)=h Z w := by
      simpa only [filledADMShiftPair,mul_zero,zero_smul,add_zero,neg_zero,zero_add,
        mul_one,one_mul,one_smul,map_zero] using f
    rw [map_sub,sub_apply,E₀,hh,sub_self]
  have z : J Z=c • Z' := by
    by_contra N
    let D : E' := c • Z'-J Z
    have P : D≠0 := sub_ne_zero.mpr (Ne.symm N)
    have X := hz (J.symm D)
    rw [J.apply_symm_apply] at X
    exact (ne_of_gt (Hp D P)) X
  have e := F ((1:ℝ),-Z) ((1:ℝ),-Z)
  simp only [filledADMShiftPair,mul_one,one_mul,one_smul,map_neg,z,neg_add_cancel,
    map_zero,zero_apply,add_zero,Real.sq_sqrt ha.le,Real.sq_sqrt ha'.le] at e
  have aeq : a=c^2*a' := by nlinarith only [e]
  exact ⟨hh,z,aeq⟩

set_option maxHeartbeats 0 in
/-- The raw endpoint tensors, not independent overlap rules for
lapse or shift, determine the exact mixed collar on any two of
its actual angular/radial charts. The original comparison time
may change by its fixed unit c. Each shift homotopy of this same
mixed tensor continues to agree under the very same true tangent
column. This is independent of derivative bounds for the cutoff. -/
theorem c30rTod5_the_same_two_native_physical_end_tensors_produce_one_ADM_interpolation_on_every_genuine_chart_overlap
    (J : E≃L[ℝ]E') (c a a' b b' : ℝ)
    (ha : 0<a) (ha' : 0<a') (hb : 0<b) (hb' : 0<b')
    (h k : E→L[ℝ]E→L[ℝ]ℝ) (h' k' : E'→L[ℝ]E'→L[ℝ]ℝ)
    (Z W : E) (Z' W' : E')
    (Hp : ∀ v : E',v≠0→0<h' v v) (Kp : ∀ v : E',v≠0→0<k' v v)
    (G : ∀ U V : ℝ×E,filledADMShiftPair (Real.sqrt a') h' Z' 1 (c*U.1,J U.2) (c*V.1,J V.2)=
      filledADMShiftPair (Real.sqrt a) h Z 1 U V)
    (M : ∀ U V : ℝ×E,filledADMShiftPair (Real.sqrt b') k' W' 1 (c*U.1,J U.2) (c*V.1,J V.2)=
      filledADMShiftPair (Real.sqrt b) k W 1 U V) :
    ∀ χ∈Icc (0:ℝ) 1,∀ μ : ℝ,∀ U V : ℝ×E,
      filledADMShiftPair (Real.sqrt (actualFillingMixSquaredLapse a' b' χ))
        (actualFillingMixSpatial h' k' χ) (actualFillingMixShift Z' W' χ) μ
        (c*U.1,J U.2) (c*V.1,J V.2)=
      filledADMShiftPair (Real.sqrt (actualFillingMixSquaredLapse a b χ))
        (actualFillingMixSpatial h k χ) (actualFillingMixShift Z W χ) μ U V := by
  obtain ⟨hh,z,A⟩ := c30rTod5_actual_endpoint_metric_pays_the_same_ADM_slots J c a a' ha ha' h h' Z Z' Hp G
  obtain ⟨kk,w,B⟩ := c30rTod5_actual_endpoint_metric_pays_the_same_ADM_slots J c b b' hb hb' k k' W W' Kp M
  intro χ χI μ U V
  let A₁ := actualFillingMixSquaredLapse a b χ
  let A₂ := actualFillingMixSquaredLapse a' b' χ
  let H₁ := actualFillingMixSpatial h k χ
  let H₂ := actualFillingMixSpatial h' k' χ
  let Z₁ := actualFillingMixShift Z W χ
  let Z₂ := actualFillingMixShift Z' W' χ
  have H (u v : E) : H₂ (J u) (J v)=H₁ u v := by
    simp only [H₁,H₂,actualFillingMixSpatial,add_apply,smul_apply,smul_eq_mul,hh,kk]
  have Zm : J Z₁=c • Z₂ := by
    simp only [Z₁,Z₂,actualFillingMixShift,map_add,map_smul,z,w,smul_add,smul_smul]
    rw [mul_comm (1-χ) c,mul_comm χ c]
  have Am : A₁=c^2*A₂ := by
    dsimp only [A₁,A₂,actualFillingMixSquaredLapse]
    rw [A,B]
    ring
  have A₁₀ : 0≤A₁ := add_nonneg (mul_nonneg (sub_nonneg.mpr χI.2) ha.le) (mul_nonneg χI.1 hb.le)
  have A₂₀ : 0≤A₂ := add_nonneg (mul_nonneg (sub_nonneg.mpr χI.2) ha'.le) (mul_nonneg χI.1 hb'.le)
  have S (U : ℝ×E) :
      J U.2+(μ*(c*U.1)) • Z₂=J (U.2+(μ*U.1) • Z₁) := by
    rw [map_add,map_smul,Zm,smul_smul]
    congr 2
    ring
  change -(Real.sqrt A₂^2*(c*U.1)*(c*V.1))+
      H₂ (J U.2+(μ*(c*U.1)) • Z₂) (J V.2+(μ*(c*V.1)) • Z₂)=
    -(Real.sqrt A₁^2*U.1*V.1)+H₁ (U.2+(μ*U.1) • Z₁) (V.2+(μ*V.1) • Z₁)
  rw [S U,S V,H,Real.sq_sqrt A₁₀,Real.sq_sqrt A₂₀,Am]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_two_native_physical_end_tensors_produce_one_ADM_interpolation_on_every_genuine_chart_overlap
