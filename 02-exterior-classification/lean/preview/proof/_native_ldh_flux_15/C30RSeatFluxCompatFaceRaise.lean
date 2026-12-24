import _native_ldh_flux_15.C30RSeatFluxCompatFaceShift

/-! The normal used in the compact Maxwell cancellation is not
another registered vector: it is the literal h-gradient of the
same original signed defining function. In the real graph chart
it is obtained by applying the inverse of the true spatial Gram
to the actual height covector. -/
namespace EMClassification.Tod3.SpinEnd
open Set Matrix SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

def actualNativeFiniteFaceRaisedHeight
    (R : ChartBilinear) (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ) : SpaceModel :=
  let h := actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
  WithLp.toLp 2 ((h⁻¹).mulVec (fun i=>ℓ (endUnitAxis i)))

theorem actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent
    (R : ChartBilinear) (J : SpaceModel→L[ℝ]SpaceTimeModel) (v : SpaceModel) :
    R (J v) (J v)=spinPhysicalQuadratic (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))) v.ofLp := by
  let V := ∑ i : Ix3,v i • endUnitAxis i
  have ve : V=v := sum_smul_endUnitAxis v
  calc
    _=R (J V) (J V) := congrArg (fun x=>R (J x) (J x)) ve.symm
    _=_ := by
      simp only [V,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
        spinPhysicalQuadratic]
      simp only [Fin.sum_univ_three,actualNativeFiniteFaceGram,Matrix.of_apply]
      ring

theorem actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents
    (R : ChartBilinear) (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ)
    (sym : ∀ a b,R a b=R b a)
    (pd : ∀ u : Tangent,u≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))) u) :
    ∀ w,R (J (actualNativeFiniteFaceRaisedHeight R J ℓ)) (J w)=ℓ w := by
  intro w
  let h := actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
  let y := fun k=>ℓ (endUnitAxis k)
  let a := (h⁻¹).mulVec y
  let ν : SpaceModel := WithLp.toLp 2 a
  have hs (i j : Ix3) : h i j=h j i := sym _ _
  have det := actual_native_spin_h_det_unit h hs pd
  have H : h.mulVec a=y := by
    change h.mulVec (h⁻¹.mulVec y)=y
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ det,Matrix.one_mulVec]
  have one (j : Ix3) : R (J ν) (J (endUnitAxis j))=ℓ (endUnitAxis j) := by
    calc
      _=R (J (∑ i : Ix3,ν i • endUnitAxis i)) (J (endUnitAxis j)) :=
        congrArg (fun w : SpaceModel=>R (J w) (J (endUnitAxis j))) (sum_smul_endUnitAxis ν).symm
      _=(h.mulVec a) j := by
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mulVec_apply]
        apply Finset.sum_congr rfl
        intro i _
        change a i*R (J (endUnitAxis i)) (J (endUnitAxis j))=
          R (J (endUnitAxis j)) (J (endUnitAxis i))*a i
        rw [sym _ _,mul_comm]
      _=_ := congrFun H j
  change R (J ν) (J w)=ℓ w
  calc
    _=R (J ν) (J (∑ i : Ix3,w i • endUnitAxis i)) :=
      congrArg (fun v : SpaceModel=>R (J ν) (J v)) (sum_smul_endUnitAxis w).symm
    _=ℓ (∑ i : Ix3,w i • endUnitAxis i) := by
      simp only [map_sum,map_smul,smul_eq_mul,one]
    _=_ := congrArg ℓ (sum_smul_endUnitAxis w)

theorem actual_native_the_real_fixed_original_face_height_pays_its_zero_Z_normal_flux_using_the_same_raised_Gram_covector_and_no_extra_gradient_data
    (B : ChartBilinear) (T : SpaceTimeModel) (D lam κ : ℝ) (D₀ : 0<D)
    (q : 1+lam*B T T≠0) (symmetric : ∀ u v,B u v=B v u)
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ)
    (T₀ X Z : SpaceModel) (Tread : T=J T₀) (face : ℓ T₀=0)
    (F : Ix4→ChartBilinear) (c : Ix4→ℝ) :
    let R := actualNativeFiniteFaceRankMetric B T D lam
    let A := actualNativeFiniteFaceTangentialRank B T lam
    let S := ℓ.ker.map J.toLinearMap
    (∀ w : SpaceModel,w≠0→0<R (J w) (J w)) →
    (∀ w : SpaceModel,R (J X) (J w)=κ*R T (J w)) →
    (∀ w : SpaceModel,R (J Z) (J w)=∑ i : Ix4,c i*F i (A (J w)) (A (J X))) →
    (∀ i n v,(∀ u∈S,B n u=0)→v∈S→F i n v=0) →
    ℓ Z=0 := by
  intro R A S pos xz rz mix
  have sym : ∀ a b,R a b=R b a :=
    actual_native_the_same_finite_face_rank_metric_is_symmetric B T D lam symmetric
  have pd (u : Tangent) (hu : u≠0) :
      0<spinPhysicalQuadratic (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))) u := by
    let v : SpaceModel := WithLp.toLp 2 u
    have v₀ : v≠0 := fun h=>hu (congrArg (fun x : SpaceModel=>x.ofLp) h)
    exact (pos v v₀).trans_eq
      (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J v)
  exact actual_native_zero_normal_shift_curvature_flux_of_the_true_h_face_from_the_same_original_four_mixed_zero_rows
    B T D lam κ D₀ q symmetric J ℓ T₀ X Z (actualNativeFiniteFaceRaisedHeight R J ℓ) Tread face F c
    pos (actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents R J ℓ sym pd)
    xz rz mix

#print axioms actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents
#print axioms actual_native_the_real_fixed_original_face_height_pays_its_zero_Z_normal_flux_using_the_same_raised_Gram_covector_and_no_extra_gradient_data
end
end EMClassification.Tod3.SpinEnd
