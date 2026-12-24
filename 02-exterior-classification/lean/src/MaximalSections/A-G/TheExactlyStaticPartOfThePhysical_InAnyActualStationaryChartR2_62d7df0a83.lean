import C30RTod5TheActualOuterAnnulusNeedsOnlyItsOwnNonpositiveFluxAndNeverRechartsTheStaticPartOfTheFilledMaximalGraph
import C30RTod5EachTemporalPhysicalEndpointPaysItsOwnADMInterpolationInputsR4
import TOD4_GRAPH_ACTUAL_OUTER_TRUE_ADMISSIBLE_SLOPE_BOUND_AND_PRICE_R5

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- With zero true covariant time-space off-diagonal row, the same
Lorentz form's inverse has zero mixed column and a positive spatial
quadratic form. This does not use an angle or a lapse bound for the
old graph. -/
theorem c30rTod5_the_real_static_outer_model_automatically_pays_the_nonnegative_weak_pairing_of_its_original_solved_height
    (G:Cov2)(x:SpaceTimeModel)(u:SpaceModel)
    (neg:(G x).det<0)(sym:(G x).transpose=G x)(clock:((G x)⁻¹) 0 0<0)
    (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (leg:∀a b,actualFillingPair4 (G x) a b=graphMinkowskiPair (L a) (L b))
    (mixed:∀i:Ix3,G x i.succ 0=0):
    (∀i:Ix3,((G x)⁻¹) i.succ 0=0) ∧
    actualOuterPhysicalFluxPair G x u u 0=0 ∧
    0≤actualOuterPhysicalFluxPair G x u u 1:=by
  let M:=G x
  let Q:=M⁻¹
  have mUnit:IsUnit M.det:=isUnit_iff_ne_zero.2 neg.ne
  have tow(i:Ix3):M 0 i.succ=0:=
    (congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i.succ 0) sym).trans (mixed i)
  let v:Ix4→ℝ:=Fin.cases 1 (fun _=>0)
  have vM:M.mulVec v=M 0 0 • v:=by
    funext i
    change (∑k:Ix4,M i k*v k)=_
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [v]
    · simpa [v] using mixed j
  have r₀:M 0 0≠0:=by
    intro Z
    have h:=congrArg (fun w:Ix4→ℝ=>Q.mulVec w) vM
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ mUnit,Matrix.one_mulVec,Z,zero_smul,Matrix.mulVec_zero] at h
    exact one_ne_zero (congrFun h 0)
  have col:Q.mulVec v=(M 0 0)⁻¹ • v:=by
    have h:=congrArg (fun w:Ix4→ℝ=>Q.mulVec w) vM
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ mUnit,Matrix.one_mulVec,Matrix.mulVec_smul] at h
    have hh:=congrArg (fun w:Ix4→ℝ=>(M 0 0)⁻¹ • w) h
    rw [smul_smul,inv_mul_cancel₀ r₀,one_smul] at hh
    exact hh.symm
  have cv(k:Ix4):Q.mulVec v k=Q k 0:=by
    change (∑i:Ix4,Q k i*v i)=_
    rw [Fin.sum_univ_succ]
    simp [v]
  have qZero(i:Ix3):Q i.succ 0=0:=by
    rw [←cv i.succ,col]
    change (M 0 0)⁻¹*(v i.succ)=0
    simp [v]
  have qSym:Q.transpose=Q:=by
    change (M⁻¹).transpose=M⁻¹
    rw [Matrix.transpose_nonsing_inv,show M.transpose=M from sym]
  have qt(i:Ix3):Q 0 i.succ=0:=
    (congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i.succ 0) qSym).trans (qZero i)
  let w:Ix4→ℝ:=Fin.cases 0 (fun i=>u i)
  let vₛ:Ix3→ℝ:=fun i=>Q.mulVec w i.succ
  have w₀:Q.mulVec w 0=0:=by
    change (∑i:Ix4,Q 0 i*w i)=_
    rw [Fin.sum_univ_succ]
    simp [w,qt]
  have vi(i:Ix3):vₛ i=∑j:Ix3,Q i.succ j.succ*u j:=by
    change (∑j:Ix4,Q i.succ j*w j)=_
    rw [Fin.sum_univ_succ]
    simp [w]
  have rW:M.mulVec (Q.mulVec w)=w:=by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ mUnit,Matrix.one_mulVec]
  have hrow(i:Ix3):(actualFillingAdaptedSpatialMetric M).mulVec vₛ i=u i:=by
    have E:=congrFun rW i.succ
    change (∑k:Ix4,M i.succ k*Q.mulVec w k)=u i at E
    rw [Fin.sum_univ_succ,w₀,mul_zero,zero_add] at E
    exact E
  have qForm: (∑ i:Ix3,∑ j:Ix3,Q i.succ j.succ*u i*u j)=
      spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) vₛ:=by
    unfold spinPhysicalQuadratic
    calc
      _=∑ i:Ix3,vₛ i*u i:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [vi,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=∑ i:Ix3,vₛ i*((actualFillingAdaptedSpatialMetric M).mulVec vₛ i):=by
        simp only [hrow]
      _=_:=by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hPos:∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) v:=
    (c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
      M mUnit sym clock L leg).2.2.1
  have pos:0≤∑i:Ix3,∑j:Ix3,Q i.succ j.succ*u i*u j:=by
    rw [qForm]
    by_cases h:vₛ=0
    · simp [h,spinPhysicalQuadratic]
    · exact (hPos vₛ h).le
  exact ⟨qZero,actualOuter_static_band_original_no_negative_signed_flux G x u neg qSym qZero pos⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_static_outer_model_automatically_pays_the_nonnegative_weak_pairing_of_its_original_solved_height
