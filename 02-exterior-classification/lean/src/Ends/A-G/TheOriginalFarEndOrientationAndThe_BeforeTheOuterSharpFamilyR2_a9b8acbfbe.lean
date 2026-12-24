import TOD2_FORWARD_KN_ACTUAL_THE_CANONICALLY_RETIMED_PHYSICAL_INPUT_OWNS_ITS_TRUE_CHARGE_POTENTIALS_AND_CORRECTED_TWIST_WITH_THEIR_FIRST_AND_SECOND_ADM_CLOCK_WEIGHTS_M84
import integration_tod3.StationaryActualFullyNormalizedErnst

/-! The constant normalization is performed once, on the unchanged spacetime and with
the original selected orientation. No identity of two unrelated choices of Ernst data. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4 Tod3.Recovery Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
set_option autoImplicit false

theorem the_same_original_time_first_end_determinant_scales_by_exactly_the_positive_clock
    (H : ClassificationInput (M:=M) (S:=S)) (α:ℝ) (ap:0<α) (p:M) (x:SpaceModel)
    (far:H.R<‖x‖) (live:H.tailSweep (0,x)∈(extChartAt STModel p).source) :
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    (writtenCoordMatrix (originalEndWrittenFrame H' p 0 x)).det=
      (writtenCoordMatrix (originalEndWrittenFrame H p 0 x)).det*α := by
  intro H'
  let L : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel):=
    (α • ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let B:=fluxBoxFrame 1 (by norm_num)
  let C:SpaceTimeModel→L[ℝ]SpaceTimeModel:=(B.toContinuousLinearMap.comp L).comp B.symm.toContinuousLinearMap
  let d:Ix4→ℝ:=Fin.cases α (fun _=>1)
  have rat : H'.tailWrite p=H.tailWrite p ∘ L:=rfl
  have lx : L (0,x)=(0,x):=by change (α*0,x)=(0,x);rw [mul_zero]
  have smooth:DifferentiableAt ℝ (H.tailWrite p) (L (0,x)):=lx.symm ▸ H.tailWrite_diff p far live
  have sc : fderiv ℝ (H'.tailWrite p) (0,x)=(fderiv ℝ (H.tailWrite p) (0,x)).comp L:=by
    rw [rat,fderiv_comp _ smooth L.differentiableAt,L.fderiv,lx]
  have frames : originalEndWrittenFrame H' p 0 x=(originalEndWrittenFrame H p 0 x).comp C:=by
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ (H'.tailWrite p) (0,x)) (B.symm v)=
      (fderiv ℝ (H.tailWrite p) (0,x)) (B.symm (B (L (B.symm v))))
    rw [sc,B.symm_apply_apply];rfl
  have diag:writtenCoordMatrix C=Matrix.diagonal d:=by
    ext i j
    refine Fin.cases ?_ (fun a=>?_) i
    · change 1*(α*(1*(eAxis j) 0))=Matrix.diagonal d 0 j
      by_cases q : (0:Ix4)=j
      · subst j;simp [eAxis,d,Matrix.diagonal_apply]
      · simp [q,eAxis,Matrix.diagonal_apply,d]
    · change (eAxis j) a.succ=Matrix.diagonal d a.succ j
      by_cases q : a.succ=j
      · subst j;simp [eAxis,d,Matrix.diagonal_apply]
      · simp [q,eAxis,Matrix.diagonal_apply,d]
  rw [frames,writtenCoordMatrix_mul,Matrix.det_mul,diag,Matrix.det_diagonal]
  simp [d,Fin.prod_univ_succ]

/-- A canonical original gauge and its *same* harmonic receipt are transported, not
chosen again. In particular the rest chart still evaluates the three original functions
on the old event with the respective one, one and two clock powers. -/
theorem the_actual_unchanged_exterior_has_a_canonical_unit_ADM_clock_gauge_with_the_literal_three_original_potential_weights
    (H : ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (Q:ActualNormalizedErnstPotentials H) (o:D.orientation=Q.o)
    (a:D.electric=Q.a) (b:D.magnetic=Q.b) (tw:D.twist=Q.ψ) :
    let α:=D.a⁻¹
    let ap:=inv_pos.mpr D.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let eq:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    ∃ Q':ActualNormalizedErnstPotentials H',
      Q'.x₀=Q.x₀ ∧ Q'.p₀.val=Q.p₀.val ∧ Q'.o=knActualOrientationOnIdenticalOriginalRegion eq D.orientation ∧
      Q'.a=(fun v=>α*D.electric v) ∧ Q'.b=(fun v=>α*D.magnetic v) ∧
      Q'.ψ=(fun v=>α^2*D.twist v) ∧ H'.g=H.g ∧ H'.F=H.F ∧
      H'.T=(fun v=>α • H.T v) ∧ H'.outside=H.outside ∧ H'.selectedEnd.ι=H.selectedEnd.ι := by
  intro α ap H' eq
  let p':H'.outside:=⟨Q.p₀.val,eq.symm ▸ Q.p₀.property⟩
  have ht : H'.tailSweep (0,Q.x₀)=H.tailSweep (0,Q.x₀):=by
    change H.flow.eval (α*0) (H.selectedEnd.ι Q.x₀)=H.flow.eval 0 (H.selectedEnd.ι Q.x₀)
    rw [mul_zero]
  let orient:=knActualOrientationOnIdenticalOriginalRegion eq D.orientation
  have hp:p'.val=H'.tailSweep (0,Q.x₀):=Q.physicalPoint.trans ht.symm
  have live:H.tailSweep (0,Q.x₀)∈(extChartAt STModel Q.p₀.val).source:=
    Q.physicalPoint ▸ mem_extChartAt_source Q.p₀.val
  have d:=the_same_original_time_first_end_determinant_scales_by_exactly_the_positive_clock H α ap Q.p₀.val Q.x₀ Q.far live
  have sign:0<orient.sign p'.val (extChartAt STModel p'.val p'.val)*(writtenCoordMatrix (originalEndWrittenFrame H' p'.val 0 Q.x₀)).det:=by
    change 0<D.orientation.sign Q.p₀.val (extChartAt STModel Q.p₀.val Q.p₀.val)*_
    rw [o,d,←mul_assoc]
    exact mul_pos Q.orientation ap
  obtain ⟨da,db,dψ,st⟩:=kn_actual_one_retimed_original_input_and_one_marked_DOC_orientation_supply_both_physical_Maxwell_contractions_the_genuine_twist_contraction_and_all_three_stationary_potentials H D α ap
  let Q':ActualNormalizedErnstPotentials H':={
    x₀:=Q.x₀,p₀:=p',far:=Q.far,physicalPoint:=hp,o:=orient,orientation:=sign
    a:=fun z=>α*D.electric z,b:=fun z=>α*D.magnetic z,ψ:=fun z=>α^2*D.twist z
    aDeriv:=da,bDeriv:=db,twistDeriv:=dψ
    aFlow:=fun x hx t=>(st x hx t).1,bFlow:=fun x hx t=>(st x hx t).2.1,twistFlow:=fun x hx t=>(st x hx t).2.2
    radiusMaxwell:=Q.radiusMaxwell,Mmaxwell:=α*Q.Mmaxwell
    MaxwellDecay:=by
      intro x hx
      obtain ⟨h1,h2⟩:=Q.MaxwellDecay x hx
      change ‖α*D.electric (H.selectedEnd.ι x)‖≤α*Q.Mmaxwell*_ ∧ ‖α*D.magnetic (H.selectedEnd.ι x)‖≤α*Q.Mmaxwell*_
      rw [a,b,norm_mul,norm_mul,Real.norm_eq_abs,abs_of_pos ap,mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left h1 ap.le,mul_le_mul_of_nonneg_left h2 ap.le⟩
    radiusTwist:=Q.radiusTwist,Mtwist:=α^2*Q.Mtwist
    twistDecay:=by
      intro x hx
      change ‖α^2*D.twist (H.selectedEnd.ι x)‖≤α^2*Q.Mtwist*_
      rw [tw,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg α),mul_assoc]
      exact mul_le_mul_of_nonneg_left (Q.twistDecay _ hx) (sq_nonneg _)}
  exact ⟨Q',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,eq,rfl⟩

#print axioms the_same_original_time_first_end_determinant_scales_by_exactly_the_positive_clock
#print axioms the_actual_unchanged_exterior_has_a_canonical_unit_ADM_clock_gauge_with_the_literal_three_original_potential_weights
end
end EMClassification.C30RSeatEnds
