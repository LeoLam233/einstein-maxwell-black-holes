import C30RTod5TheRealPositiveParameterOuterCapAndItsWholeActiveCutoffUseOneCanonicalCartesianTimeOnBothPhysicalPagesR3
import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "M₄" => (Matrix Ix4 Ix4 ℝ)

def c30rTod5CanonicalUnitOuterCartesianModel (s:ℝ) : M₄ :=
  c30rTod5TrueADMEndH s •
    c30rTod5ActualTimeSpatialBlock (-(1/c30rTod5TrueADMEndQ s)^2) (1:Matrix Ix3 Ix3 ℝ)

theorem c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter
    (s : ℝ) (sp : 0<s) :
    let M := c30rTod5CanonicalUnitOuterCartesianModel s
    M.det<0 ∧ M.transpose=M ∧ (M⁻¹) 0 0<0 ∧
    (∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 M a b=graphMinkowskiPair (L a) (L b)) ∧
    actualFillingPair4 M (eAxis 0) (eAxis 0)<0 := by
  intro M
  let H := c30rTod5TrueADMEndH s
  let q := c30rTod5TrueADMEndQ s
  have h : 0<H := by unfold H c30rTod5TrueADMEndH; positivity
  have qp : 0<q := by unfold q c30rTod5TrueADMEndQ; positivity
  let a := H*(1/q)^2
  have ap:0<a:=mul_pos h (sq_pos_of_pos (one_div_pos.mpr qp))
  let g : Matrix Ix3 Ix3 ℝ := H • 1
  have sy:g.transpose=g:=by simp [g]
  have gpos (v : Ix3→ℝ) (ne : v≠0) : 0<spinPhysicalQuadratic g v := by
    classical
    have hn : ∃ i,v i≠0 := by by_contra! h; exact ne (funext h)
    obtain ⟨i,hi⟩:=hn
    have E:spinPhysicalQuadratic g v=∑ k:Ix3,H*v k^2:=by
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro k _
      simp [Matrix.smul_apply, Matrix.one_apply, g, pow_two, ite_mul, mul_ite, Finset.mul_sum] <;> ring
    rw [E]
    exact (mul_pos h (sq_pos_of_ne_zero hi)).trans_le
      (Finset.single_le_sum (fun j _=>mul_nonneg h.le (sq_nonneg _)) (Finset.mem_univ i))
  have shape : M=c30rTod5ActualTimeSpatialBlock (-a) g := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [M,c30rTod5CanonicalUnitOuterCartesianModel,H,q,a,g,c30rTod5ActualTimeSpatialBlock]
  let b := c30rTod5ActualTimeSpatialBlock (-a) g
  have A := c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    a g 0 0 ap sy gpos
  have no : actualFillingADMShiftMatrix b 0 0=b := by
    have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
      ext i j
      simp [rankTerm_slot]
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
      add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  change (actualFillingADMShiftMatrix b 0 0).det<0 ∧
    (actualFillingADMShiftMatrix b 0 0).transpose=actualFillingADMShiftMatrix b 0 0 ∧
    ((actualFillingADMShiftMatrix b 0 0)⁻¹) 0 0= -1/a ∧_ at A
  rw [no] at A
  rw [shape]
  refine ⟨A.1,A.2.1,?_,A.2.2.2,?_⟩
  · rw [A.2.2.1]
    exact div_neg_of_neg_of_pos (by norm_num) ap
  · rw [c30rTod5_true_written_pair_on_basis_columns]
    exact neg_lt_zero.mpr ap

theorem c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band (δ:ℝ)(dp:0<δ) :
    ContinuousOn c30rTod5CanonicalUnitOuterCartesianModel (Icc δ 1) := by
  intro s hs
  have sp:=dp.trans_le hs.1
  let t:=fun x:ℝ=>x*(1+x)/2
  have tp : 0<t s:=by unfold t; positivity
  have tc : ContDiff ℝ ∞ t:=by unfold t;fun_prop
  have hm : ContDiffAt ℝ ∞ c30rTod5TrueADMEndH s := by
    unfold c30rTod5TrueADMEndH
    first
    | exact (contDiffAt_id.pow 2).mul (tc.contDiffAt.rpow_const_of_ne tp.ne')
    | exact (tc.contDiffAt.rpow_const_of_ne tp.ne').mul (contDiffAt_id.pow 2)
  have qm : ContDiffAt ℝ ∞ c30rTod5TrueADMEndQ s := by
    unfold c30rTod5TrueADMEndQ
    exact (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) (by positivity)
  have qp : 0<c30rTod5TrueADMEndQ s:=by unfold c30rTod5TrueADMEndQ;positivity
  have a : ContinuousAt (fun s=>-(1/c30rTod5TrueADMEndQ s)^2) s :=
    ((continuousAt_const.div qm.continuousAt qp.ne').pow 2).neg
  have H : ContinuousAt c30rTod5CanonicalUnitOuterCartesianModel s := by
    unfold c30rTod5CanonicalUnitOuterCartesianModel
    refine hm.continuousAt.smul ?_
    refine continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>?_))
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,Fin.cases_succ] <;>
      first | exact a | exact continuousAt_const
  exact H.continuousWithinAt

theorem c30rTod5_one_true_unrotated_cartesian_time_price_pays_the_same_nonlinear_blend_on_the_whole_closed_positive_band
    (δ:ℝ)(dp:0<δ):
    ∃ η>0,∀s∈Icc δ 1,∀G:M₄, dist G (c30rTod5CanonicalUnitOuterCartesianModel s)<η→
      ∀ χ∈Icc (0:ℝ) 1,
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧
      actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G
        (c30rTod5CanonicalUnitOuterCartesianModel s) χ) (eAxis 0) (eAxis 0)<0 := by
  let M:=c30rTod5CanonicalUnitOuterCartesianModel
  have sign (s:ℝ) (hs:s∈Icc δ 1) := c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter
    s (dp.trans_le hs.1)
  obtain ⟨η,ep,price⟩:= c30rTod5_one_true_scaled_model_margin_pays_the_actual_filled_annulus_path
    (Icc δ 1) isCompact_Icc M (fun _=>eAxis 0)
    (c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band δ dp) continuousOn_const
    (fun s hs=>⟨(sign s hs).1,(sign s hs).2.1,(sign s hs).2.2.1,(sign s hs).2.2.2.1⟩)
    (fun s hs=>(sign s hs).2.2.2.2)
  exact ⟨η,ep,fun s hs G hg χ hc=>price s hs G χ hc hg⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_unrotated_cartesian_time_price_pays_the_same_nonlinear_blend_on_the_whole_closed_positive_band
