import C30RTod5TheActualScaledInstalledRatioChartWithItsUnitJacobianPaysTheInvertibleFourColumnAndTheExactOriginalMetricBilinearGermR4
import C30RTod5TheSameRoundedOldProfileHasItsActualUnroundedPowerClockOnEveryGenuineActiveOrRetainedScaledGermR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual ratio germ with one invertible derivative is enough
to register all the true metric coefficients, coframe isomorphisms
and signatures in the open chart required by the four-dimensional
physical curvature transfer. -/
theorem c30rTod5_the_literal_scaled_original_metric_builds_its_own_open_curvature_comparison_germ
    (G:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)(ε:ℝ)(ep:0<ε)
    (O A:Set SpaceTimeModel)(Oo:IsOpen O)(Ao:IsOpen A)(zA:z∈A)(Fz:F z∈O)
    (f:ContDiffOn ℝ ∞ F A)(g:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (gs:∀x∈O,(G x).transpose=G x)(gd:∀x∈O,(G x).det<0)
    (ju:IsUnit (actualChartJacobian F z).det):
    let J:=actualChartJacobian F
    let H:Cov2:=fun w=>(ε⁻¹^2) • ((J w).transpose*G (F w)*J w)
    ∃P:Set SpaceTimeModel,IsOpen P ∧ z∈P ∧ P⊆A ∧ MapsTo F P O ∧
      (∀i j,ContDiffOn ℝ ∞ (fun w=>H w i j) P) ∧
      (∀w∈P,(H w).transpose=H w) ∧ (∀w∈P,(H w).det<0) ∧
      ∀ᶠ w in 𝓝 z,w∈P ∧ F w∈O ∧
        (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F w) ∧
        DifferentiableAt ℝ F w ∧
        ∀e d,chartB G (F w) (fderiv ℝ F w e) (fderiv ℝ F w d)=ε^2*chartB H w e d:=by
  intro J H
  have jS(i j:Ix4):ContDiffOn ℝ ∞ (fun w=>J w i j) A:=by
    let E:(SpaceTimeModel→L[ℝ]SpaceTimeModel)→L[ℝ]ℝ:=
      (axisRead i).comp (ContinuousLinearMap.apply ℝ SpaceTimeModel (eAxis j))
    have u:ContDiffOn ℝ ∞ (fun w=>E (fderiv ℝ F w)) A:=
      E.contDiff.comp_contDiffOn (f.fderiv_of_isOpen Ao (by simp))
    refine u.congr (fun w h=>?_ )
    exact actual_axis_jacobian F w ((f.contDiffAt (Ao.mem_nhds h)).differentiableAt (by simp)) i j
  have MC:ContinuousOn J A:=
    continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(jS i j).continuousOn))
  have DC:ContinuousOn (fun w=>(J w).det) A:=
    (by fun_prop : Continuous (fun M:Matrix Ix4 Ix4 ℝ=>M.det)).comp_continuousOn MC
  let P:=(A∩F⁻¹' O)∩(fun w=>(J w).det)⁻¹' {(0:ℝ)}ᶜ
  have O₀:IsOpen (A∩F⁻¹' O):=f.continuousOn.isOpen_inter_preimage Ao Oo
  have Po:IsOpen P:=(DC.mono inter_subset_left).isOpen_inter_preimage O₀ isClosed_singleton.isOpen_compl
  have zp:z∈P:=⟨⟨zA,Fz⟩,(isUnit_iff_ne_zero.mp ju)⟩
  have pA:P⊆A:=fun w hw=>hw.1.1
  have FO:MapsTo F P O:=fun w hw=>hw.1.2
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun w=>G (F w) i j) P:=(g i j).comp (f.mono pA) FO
  have qS(i j:Ix4):ContDiffOn ℝ ∞ (fun w=>H w i j) P:=by
    unfold H
    simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul]
    exact contDiffOn_const.mul
      (ContDiffOn.sum (s:=Finset.univ) fun (k:Ix4) _=>(ContDiffOn.sum (s:=Finset.univ) fun (l:Ix4) _=>((jS l i).mono pA).mul (gS l k)).mul ((jS k j).mono pA))
  have sy(w:SpaceTimeModel)(hw:w∈P):(H w).transpose=H w:=by
    unfold H
    rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,gs _ (FO hw)]
    rw [Matrix.mul_assoc]
  have det(w:SpaceTimeModel)(hw:w∈P):(H w).det<0:=by
    have Jn:(J w).det≠0:=hw.2
    have Y:(J w).det^2*(G (F w)).det<0:=mul_neg_of_pos_of_neg (sq_pos_of_ne_zero Jn) (gd _ (FO hw))
    have M:((J w).transpose*G (F w)*J w).det<0:=by
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
      convert Y using 1 <;> ring
    unfold H
    rw [Matrix.det_smul]
    exact mul_neg_of_pos_of_neg (by positivity) M
  refine ⟨P,Po,zp,pA,FO,qS,sy,det,?_⟩
  filter_upwards [Po.eventually_mem zp] with w hw
  have df:DifferentiableAt ℝ F w:=(f.contDiffAt (Ao.mem_nhds (pA hw))).differentiableAt (by simp)
  obtain ⟨L,Q⟩:=
    c30rTod5_the_unit_actual_scaled_inverse_jacobian_supplies_its_own_four_direction_equivalence_and_literal_full_metric_pullback
      F w ε ep G H df (isUnit_iff_ne_zero.mpr hw.2) rfl
  exact ⟨hw,FO hw,L,df,Q⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_scaled_original_metric_builds_its_own_open_curvature_comparison_germ
