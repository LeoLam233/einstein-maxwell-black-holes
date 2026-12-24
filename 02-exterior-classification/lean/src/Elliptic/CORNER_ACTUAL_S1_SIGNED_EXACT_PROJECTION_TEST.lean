import integration_tod3.SpinActualSpatialPiolaDivergence
import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_COMPACT_EXACT_STOKES
import Mathlib.Topology.Maps.Proper.Basic

/-! Compact signed pullback of an exact three-form. This is
the Piola identity for an actual proper coordinate map and
allows critical points: no inverse Jacobian is formed. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOriginalProjection_written_compact_partial_is_integrable
    (f : SpaceModel→ℝ) (s : ContDiff ℝ 1 f) (k : HasCompactSupport f) (v : SpaceModel) :
    Integrable (fun x=>fderiv ℝ f x v) := by
  exact ((s.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
    (k.fderiv_apply ℝ v)

theorem actualOriginalProjection_written_compact_partial_integral_zero
    (f : SpaceModel→ℝ) (s : ContDiff ℝ 1 f) (k : HasCompactSupport f) (v : SpaceModel) :
    (∫ x,fderiv ℝ f x v)=0 := by
  let q := fun x=>fderiv ℝ f x v
  have iq : Integrable q := actualOriginalProjection_written_compact_partial_is_integrable f s k v
  have ip : Integrable f := s.continuous.integrable_of_hasCompactSupport k
  have J := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=(volume : Measure SpaceModel)) (B:=ContinuousLinearMap.mul ℝ ℝ)
    (f:=fun _ : SpaceModel=>(1:ℝ)) (f':=fun _=>0) (g:=f) (g':=q) (v:=v)
    (by simp) (by simpa using iq) (by simpa using ip)
    (fun x _=>(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).hasLineDerivAt v)
    (fun x _=>(s.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
  simpa using J

theorem actualOriginalProjection_written_compact_density_Stokes
    (W : SpaceModel→Tangent) (s : ∀ i,ContDiff ℝ 1 (fun x=>W x i))
    (k : ∀ i,HasCompactSupport (fun x=>W x i)) :
    (∫ x,actualSpatialCoordinateDivergence W x)=0 := by
  unfold actualSpatialCoordinateDivergence normCutSpatialPartial
  rw [integral_finsetSum _ (fun i _=>actualOriginalProjection_written_compact_partial_is_integrable
    _ (s i) (k i) (endUnitAxis i))]
  simp_rw [actualOriginalProjection_written_compact_partial_integral_zero _ (s _) (k _)]
  simp

theorem actualOriginalProjection_same_C2_map_signed_exact_test_vanishes
    (F : SpaceModel→SpaceModel) (d : ContDiff ℝ 2 F)
    (U : SpaceModel→Tangent) (uc : ∀ j,ContDiff ℝ 1 (fun y=>U y j))
    (K : Set SpaceModel) (CK : IsCompact (F⁻¹'K)) (closed : IsClosed (F⁻¹'K))
    (off : ∀ y∉K,U y=0) :
    (∫ x,(actualSpatialJacobian F x).det*actualSpatialCoordinateDivergence U (F x))=0 := by
  let W := actualSpatialPiolaDensity F U
  have jd (a b : Ix3) : ContDiff ℝ 1 (fun y=>actualSpatialJacobian F y a b) := by
    let r : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
    simp_rw [actualSpatialJacobian,actual_spatial_transfer_axis]
    change ContDiff ℝ 1 (fun y=>r (fderiv ℝ F y (endUnitAxis b)))
    have A := (d.fderiv_right (m:=1) (by norm_num)).clm_apply
      (contDiff_const (c:=endUnitAxis b))
    exact r.contDiff.comp A
  have ad (i j : Ix3) : ContDiff ℝ 1 (fun y=>(actualSpatialJacobian F y).adjugate i j) := by
    rw [show (fun y=>(actualSpatialJacobian F y).adjugate i j)=_ from
      funext (fun y=>actual_spatial_positive_adjugate_cyclic (actualSpatialJacobian F y) i j)]
    exact ((jd _ _).mul (jd _ _)).sub ((jd _ _).mul (jd _ _))
  have c (j : Ix3) : ContDiff ℝ 1 (fun y=>U (F y) j) :=
    (uc j).comp (d.of_le (by norm_num))
  have sm (i : Ix3) : ContDiff ℝ 1 (fun y=>W y i) := by
    change ContDiff ℝ 1 (fun y=>∑ j : Ix3,(actualSpatialJacobian F y).adjugate i j*U (F y) j)
    simp only [Fin.sum_univ_three]
    exact (((ad i 0).mul (c 0)).add ((ad i 1).mul (c 1))).add ((ad i 2).mul (c 2))
  have cp (i : Ix3) : HasCompactSupport (fun y=>W y i) := by
    apply CK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ closed
    intro y Y
    by_contra L
    apply Y
    change (actualSpatialJacobian F y).adjugate.mulVec (U (F y)) i=0
    rw [off _ L,Matrix.mulVec_zero]
    rfl
  have E (x : SpaceModel) : actualSpatialCoordinateDivergence W x=
      (actualSpatialJacobian F x).det*actualSpatialCoordinateDivergence U (F x) :=
    actual_spatial_Piola_density_divergence F U x d.contDiffAt
      (fun j=>(uc j).differentiable one_ne_zero (F x))
  simpa only [E] using actualOriginalProjection_written_compact_density_Stokes W sm cp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_written_compact_density_Stokes
#print axioms EMClassification.Tod4.actualOriginalProjection_same_C2_map_signed_exact_test_vanishes
