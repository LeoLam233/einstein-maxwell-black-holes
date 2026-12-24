import C30RSeat03CornerUniform
import C30RSeat03CornerRead
open Set Filter Function Matrix Metric
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

abbrev C30RCornerMetricFamily := C30RCornerParameter → Matrix Ix4 Ix4 ℝ
def c30rCornerCutPressure (M : C30RCornerMetricFamily) (L p : ℝ) (w : C30RCornerParameter) : ℝ :=
  let q := (M w)⁻¹
  let b := c30rCornerParamSlope L p w
  (-(q 0 0)+2*q 0 1*b-q 1 1*b^2)
def c30rCornerCutFlux (M : C30RCornerMetricFamily) (L p : ℝ) (i : Ix4) (w : C30RCornerParameter) : ℝ :=
  let q := (M w)⁻¹
  Real.sqrt (-(M w).det)*(q i 1*c30rCornerParamSlope L p w-q i 0)/Real.sqrt (c30rCornerCutPressure M L p w)
def c30rCornerCutMean (M : C30RCornerMetricFamily) (L p : ℝ) (w : C30RCornerParameter) : ℝ :=
  (∑ i:Ix4,(fderiv ℝ (c30rCornerCutFlux M L p i) w) (0,0,eAxis i))/Real.sqrt (-(M w).det)
def c30rCornerCutRoom (M : C30RCornerMetricFamily) (L p : ℝ) (O : Set C30RCornerParameter) :
    Set C30RCornerParameter := {w | w∈O ∧ 0<w.2.2 1 ∧ (M w).det<0 ∧ 0<c30rCornerCutPressure M L p w}

/-- Eliminate the free inverse and first-derivative budgets for a joint
covariant metric family. In the cutoff application below, all coefficients are
the explicit interpolation of the *original* metric at two physical events. -/
theorem c30r_real_angular_cut_tensor_prices_its_own_inv_flux_and_four_dimensional_first_jet
    (M : C30RCornerMetricFamily) (L p : ℝ) (O : Set C30RCornerParameter) (oo : IsOpen O)
    (ms : ∀ i j,ContDiffOn ℝ ∞ (fun w=>M w i j) O) :
    let R := c30rCornerCutRoom M L p O
    IsOpen R ∧ (∀ i,ContDiffOn ℝ ∞ (c30rCornerCutFlux M L p i) R) ∧ ContDiffOn ℝ ∞ (c30rCornerCutMean M L p) R := by
  intro R
  let x := fun w:C30RCornerParameter=>w.2.2 1
  have xc : ContDiff ℝ ∞ x :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have ds := actualMatrix_det_contDiffOn O M ms
  let V := {w | w∈O ∧ 0<x w ∧ (M w).det<0}
  have vo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]; intro w H
    obtain ⟨a,r,d⟩ := (show w∈O ∧ 0<x w ∧ (M w).det<0 from H)
    filter_upwards [oo.mem_nhds a,xc.continuous.continuousAt.eventually (lt_mem_nhds r),
      (ds.continuousOn.continuousAt (oo.mem_nhds a)).eventually (gt_mem_nhds d)] with q aq rq dq
    exact ⟨aq,rq,dq⟩
  have sub : V⊆O := fun w h=>h.1
  have qs (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>(M w)⁻¹ i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V M (fun i j=>(ms i j).mono sub) (fun w hw=>(show (M w).det<0 from hw.2.2).ne) i j
  have powS : ContDiffOn ℝ ∞ (fun w=>(x w)^(p-1)) V := by
    apply (((xc.contDiffOn.log (fun w hw=>(show 0<x w from hw.2.1).ne')).mul (contDiffOn_const (c:=p-1))).exp).congr
    intro w hw; exact Real.rpow_def_of_pos (show 0<x w from hw.2.1) _
  have b : ContDiffOn ℝ ∞ (c30rCornerParamSlope L p) V :=
    (contDiffOn_const.mul (contDiff_fst.comp contDiff_snd).contDiffOn).mul powS
  have ps : ContDiffOn ℝ ∞ (c30rCornerCutPressure M L p) V :=
    ((qs 0 0).neg.add ((contDiffOn_const.mul (qs 0 1)).mul b)).sub ((qs 1 1).mul (b.pow 2))
  have rv : R⊆V := fun w h=>⟨h.1,h.2.1,h.2.2.1⟩
  have ro : IsOpen R := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    have v : w∈V := rv hw
    have sp : 0<c30rCornerCutPressure M L p w := hw.2.2.2
    filter_upwards [vo.mem_nhds v,(ps.continuousOn.continuousAt (vo.mem_nhds v)).eventually (lt_mem_nhds sp)] with q m p0
    exact ⟨m.1,m.2.1,m.2.2,p0⟩
  have den : ContDiffOn ℝ ∞ (fun w=>Real.sqrt (-(M w).det)) R :=
    ((ds.mono (rv.trans sub)).neg).sqrt (fun w h=>neg_ne_zero.mpr (show (M w).det<0 from h.2.2.1).ne)
  have pr := (ps.mono rv).sqrt (fun w h=>(show 0<c30rCornerCutPressure M L p w from h.2.2.2).ne')
  have F (i:Ix4) : ContDiffOn ℝ ∞ (c30rCornerCutFlux M L p i) R :=
    (den.mul ((((qs i 1).mono rv).mul (b.mono rv)).sub ((qs i 0).mono rv))).div pr
      (fun w h=>Real.sqrt_ne_zero'.mpr h.2.2.2)
  have D (i:Ix4) : ContDiffOn ℝ ∞ (fun w=>(fderiv ℝ (c30rCornerCutFlux M L p i) w) ((0,0,eAxis i):C30RCornerParameter)) R :=
    ((F i).fderiv_of_isOpen ro (m:=∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨ro,F,?_⟩
  exact (actualGraph_smooth_sum_of_native_coefficients_on_exact_room R Finset.univ _ (fun i _=>D i)).div den
    (fun w h=>Real.sqrt_ne_zero'.mpr (neg_pos.mpr h.2.2.1))

/-- The projection is to the angular point of the *same event*, not a flat
matrix placed at a separate point or an independently interpolated lapse. -/
def c30rCornerAngularFoot (x:C30RCornerCoord) : C30RCornerCoord := ![0,0,x 2,x 3]
def c30rCornerRatioCut (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ : ℝ)
    (χ : ℝ→ℝ) : C30RCornerMetricFamily :=
  fun w=>
  let real := c30rCornerParamMetric G κ y₁ y₂ w
  let foot := c30rCornerParamMetric (G ∘ c30rCornerAngularFoot) κ y₁ y₂ w
  (1-χ (w.2.2 1)) • foot + χ (w.2.2 1) • real

theorem c30r_ratio_cut_of_same_real_metric_and_its_own_zero_section_is_a_smooth_true_metric_family
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ : ℝ) (χ:ℝ→ℝ)
    (cs : ContDiff ℝ ∞ χ) (U : Set C30RCornerCoord) (uo : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U) :
    let V := (c30rCornerRegEvent κ y₁ y₂ ⁻¹' U) ∩ (c30rCornerRegEvent κ y₁ y₂ ⁻¹' (c30rCornerAngularFoot ⁻¹' U))
    IsOpen V ∧ (∀ i j,ContDiffOn ℝ ∞ (fun w=>c30rCornerRatioCut G κ y₁ y₂ χ w i j) V) ∧
      ∀ a (z:SpaceTimeModel),
        c30rCornerRatioCut G κ y₁ y₂ χ (0,a,z)=c30rCornerParamMetric G κ y₁ y₂ (0,a,z) := by
  intro V
  let ev := c30rCornerRegEvent κ y₁ y₂
  have E := (c30r_corner_regular_event_and_frame_are_smooth κ y₁ y₂).1
  have f : ContDiff ℝ ∞ c30rCornerAngularFoot := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [c30rCornerAngularFoot] <;> fun_prop
  have vo : IsOpen V := (uo.preimage E.continuous).inter ((uo.preimage f.continuous).preimage E.continuous)
  have R := c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero G κ y₁ y₂ U V reg (fun _ h=>h.1)
  have S := c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero (G∘c30rCornerAngularFoot)
    κ y₁ y₂ (c30rCornerAngularFoot ⁻¹' U) V (fun i j=>(reg i j).comp f.contDiffOn (fun _ h=>h)) (fun _ h=>h.2)
  have x : ContDiff ℝ ∞ (fun w:C30RCornerParameter=>w.2.2 1) :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have t := (cs.comp x).contDiffOn (s:=V)
  refine ⟨vo,fun i j=>((contDiffOn_const.sub t).mul (S i j)).add (t.mul (R i j)),?_⟩
  intro a z
  have same : c30rCornerParamMetric (G∘c30rCornerAngularFoot) κ y₁ y₂ (0,a,z)=
      c30rCornerParamMetric G κ y₁ y₂ (0,a,z) := by
    unfold c30rCornerParamMetric c30rCornerScaledMetric
    simp [c30rCornerScaledMap,c30rCornerAngularFoot]
  unfold c30rCornerRatioCut
  rw [same,←add_smul,sub_add_cancel,one_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_ratio_cut_of_same_real_metric_and_its_own_zero_section_is_a_smooth_true_metric_family
