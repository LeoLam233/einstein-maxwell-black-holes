import _native_ldh_flux_15.C30RSeatFluxCompatFaceRank

/-! In the same actual compact h chart, Z is obtained by raising
the contraction of Ω with the original horizontal shift.
The actual shift is tangent and the original four two-forms
have no mixed entries; this pays the genuine ds(Z)=0 trace
required by the global weak switch, with no second field. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

theorem actual_native_zero_normal_shift_curvature_flux_of_the_true_h_face_from_the_same_original_four_mixed_zero_rows
    (B : ChartBilinear) (T : SpaceTimeModel) (D lam κ : ℝ) (D₀ : 0<D)
    (q : 1+lam*B T T≠0) (symmetric : ∀ u v,B u v=B v u)
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ)
    (T₀ X Z ν : SpaceModel) (Tread : T=J T₀) (face : ℓ T₀=0)
    (F : Ix4→ChartBilinear) (c : Ix4→ℝ) :
    let R := actualNativeFiniteFaceRankMetric B T D lam
    let A := actualNativeFiniteFaceTangentialRank B T lam
    let S := ℓ.ker.map J.toLinearMap
    (∀ w : SpaceModel,w≠0→0<R (J w) (J w)) →
    (∀ w : SpaceModel,R (J ν) (J w)=ℓ w) →
    (∀ w : SpaceModel,R (J X) (J w)=κ*R T (J w)) →
    (∀ w : SpaceModel,R (J Z) (J w)=∑ i : Ix4,c i*F i (A (J w)) (A (J X))) →
    (∀ i n v,(∀ u∈S,B n u=0)→v∈S→F i n v=0) →
    ℓ Z=0 := by
  intro R A S pos grad shift curv mix
  have XT : X=κ • T₀ := by
    let v := X-κ • T₀
    have H : R (J v) (J v)=0 := by
      have first:J v=J X-κ • J T₀ := by simp only [v,map_sub,map_smul]
      calc
        _=(R (J X)-κ • R (J T₀)) (J v) := by
          exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (J v))
            ((congrArg R first).trans (by simp only [map_sub,map_smul]))
        _=R (J X) (J v)-κ*R (J T₀) (J v) := rfl
        _=0 := by rw [←Tread,shift v,sub_self]
    have V : v=0 := by
      by_contra bad
      exact (pos v bad).ne' H
    exact sub_eq_zero.mp V
  have TS : T∈S := ⟨T₀,face,Tread.symm⟩
  have XS : J X∈S := by
    have xa : X∈ℓ.ker := by
      change ℓ X=0
      rw [XT,map_smul,face,smul_zero]
    exact ⟨X,xa,rfl⟩
  have N (v : SpaceTimeModel) (hv : v∈S) : R (J ν) v=0 := by
    obtain ⟨w,hw,rfl⟩ := hv
    exact (grad w).trans hw
  have mixed (i : Ix4) : F i (A (J ν)) (A (J X))=0 :=
    actual_native_the_real_section_rank_keeps_each_original_face_mixed_zero_for_the_same_true_normal_and_every_real_angle_tangent
      B (F i) T (J ν) D lam D₀ q S TS symmetric N (mix i) (J X) XS
  calc
    _=R (J ν) (J Z) := (grad Z).symm
    _=R (J Z) (J ν) := actual_native_the_same_finite_face_rank_metric_is_symmetric B T D lam symmetric _ _
    _=∑ i : Ix4,c i*F i (A (J ν)) (A (J X)) := curv ν
    _=0 := by simp only [mixed,mul_zero,Finset.sum_const_zero]

#print axioms actual_native_zero_normal_shift_curvature_flux_of_the_true_h_face_from_the_same_original_four_mixed_zero_rows
end
end EMClassification.Tod3.SpinEnd

