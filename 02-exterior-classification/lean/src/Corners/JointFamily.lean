import C30RSeat03CornerCutEstimate
import C30RSeat03CornerCutRead
open Set Filter Function Metric Matrix
open scoped Topology BigOperators ContDiff Matrix
namespace EMClassification.Tod4
noncomputable section
/-- Variable physical center (y¹,y²) stays before the amplitude and the event;
it is differentiated for estimates, never in any of the four divergence slots. -/
abbrev C30RJointCenter := ℝ × (ℝ×ℝ)
abbrev C30RJointDomain := ℝ × C30RCornerCoord
abbrev C30RJointParameter := ℝ × C30RJointCenter × ℝ × SpaceTimeModel
abbrev C30RJointMetricFamily := C30RJointParameter→Matrix Ix4 Ix4 ℝ
def c30rJointSlope (L p:ℝ) (w:C30RJointParameter) : ℝ :=
  c30rCornerParamSlope L p (w.1,w.2.2)
def c30rJointPressure (M : C30RJointMetricFamily) (L p : ℝ) (w : C30RJointParameter) : ℝ :=
  let q := (M w)⁻¹
  let b := c30rJointSlope L p w
  (-(q 0 0)+2*q 0 1*b-q 1 1*b^2)
def c30rJointFlux (M : C30RJointMetricFamily) (L p : ℝ) (i : Ix4) (w : C30RJointParameter) : ℝ :=
  let q := (M w)⁻¹
  Real.sqrt (-(M w).det)*(q i 1*c30rJointSlope L p w-q i 0)/Real.sqrt (c30rJointPressure M L p w)
def c30rJointMean (M : C30RJointMetricFamily) (L p : ℝ) (w : C30RJointParameter) : ℝ :=
  (∑ i:Ix4,(fderiv ℝ (c30rJointFlux M L p i) w) (0,0,0,eAxis i))/Real.sqrt (-(M w).det)
def c30rJointRoom (M : C30RJointMetricFamily) (L p : ℝ) (O : Set C30RJointParameter) :
    Set C30RJointParameter := {w | w∈O ∧ 0<w.2.2.2 1 ∧ (M w).det<0 ∧ 0<c30rJointPressure M L p w}

/-- Eliminate the free inverse and first-derivative budgets for a joint
covariant metric family. In the cutoff application below, all coefficients are
the explicit interpolation of the *original* metric at two physical events. -/
theorem c30r_parameter_and_center_deformations_have_one_actual_smooth_four_divergence
    (M : C30RJointMetricFamily) (L p : ℝ) (O : Set C30RJointParameter) (oo : IsOpen O)
    (ms : ∀ i j,ContDiffOn ℝ ∞ (fun w=>M w i j) O) :
    let R := c30rJointRoom M L p O
    IsOpen R ∧ (∀ i,ContDiffOn ℝ ∞ (c30rJointFlux M L p i) R) ∧ ContDiffOn ℝ ∞ (c30rJointMean M L p) R := by
  intro R
  let x := fun w:C30RJointParameter=>w.2.2.2 1
  have xc : ContDiff ℝ ∞ x :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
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
  have b : ContDiffOn ℝ ∞ (c30rJointSlope L p) V :=
    (contDiffOn_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).mul powS
  have ps : ContDiffOn ℝ ∞ (c30rJointPressure M L p) V :=
    ((qs 0 0).neg.add ((contDiffOn_const.mul (qs 0 1)).mul b)).sub ((qs 1 1).mul (b.pow 2))
  have rv : R⊆V := fun w h=>⟨h.1,h.2.1,h.2.2.1⟩
  have ro : IsOpen R := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    have v : w∈V := rv hw
    have sp : 0<c30rJointPressure M L p w := hw.2.2.2
    filter_upwards [vo.mem_nhds v,(ps.continuousOn.continuousAt (vo.mem_nhds v)).eventually (lt_mem_nhds sp)] with q m p0
    exact ⟨m.1,m.2.1,m.2.2,p0⟩
  have den : ContDiffOn ℝ ∞ (fun w=>Real.sqrt (-(M w).det)) R :=
    ((ds.mono (rv.trans sub)).neg).sqrt (fun w h=>neg_ne_zero.mpr (show (M w).det<0 from h.2.2.1).ne)
  have pr := (ps.mono rv).sqrt (fun w h=>(show 0<c30rJointPressure M L p w from h.2.2.2).ne')
  have F (i:Ix4) : ContDiffOn ℝ ∞ (c30rJointFlux M L p i) R :=
    (den.mul ((((qs i 1).mono rv).mul (b.mono rv)).sub ((qs i 0).mono rv))).div pr
      (fun w h=>Real.sqrt_ne_zero'.mpr h.2.2.2)
  have D (i:Ix4) : ContDiffOn ℝ ∞ (fun w=>(fderiv ℝ (c30rJointFlux M L p i) w) ((0,0,0,eAxis i):C30RJointParameter)) R :=
    ((F i).fderiv_of_isOpen ro (m:=∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨ro,F,?_⟩
  exact (actualGraph_smooth_sum_of_native_coefficients_on_exact_room R Finset.univ _ (fun i _=>D i)).div den
    (fun w h=>Real.sqrt_ne_zero'.mpr (neg_pos.mpr h.2.2.1))


def c30rJointReg (κ:ℝ) (w:C30RJointParameter) : C30RCornerCoord :=
  c30rCornerRegEvent κ w.2.1.2.1 w.2.1.2.2 (w.1,w.2.2)
def c30rJointSameCut (G:ℝ→C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ:ℝ) (χ:ℝ→ℝ) : C30RJointMetricFamily :=
  fun w=>c30rCornerRatioCut (G w.2.1.1) κ w.2.1.2.1 w.2.1.2.2 χ (w.1,w.2.2)
def c30rJointSlice (U:Set C30RJointDomain) (s:ℝ): Set C30RCornerCoord := (fun x=>(s,x)) ⁻¹' U

theorem c30r_joint_geometry_has_its_own_regular_fixed_parameter_slice
    (G:ℝ→C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (s:ℝ) (U:Set C30RJointDomain) (o:IsOpen U)
    (h:∀ i j,ContDiffOn ℝ ∞ (fun z=>G z.1 z.2 i j) U) :
    IsOpen (c30rJointSlice U s) ∧ ∀ i j,ContDiffOn ℝ ∞ (fun z=>G s z i j) (c30rJointSlice U s):=by
  have a:ContDiff ℝ ∞ (fun x:C30RCornerCoord=>(s,x)):=contDiff_const.prodMk contDiff_id
  exact ⟨o.preimage a.continuous,fun i j=>(h i j).comp a.contDiffOn (fun _ m=>m)⟩

def c30rJointGeomRoom (κ:ℝ) (U:Set C30RJointDomain) : Set C30RJointParameter :=
  (fun w=>(w.2.1.1,c30rJointReg κ w)) ⁻¹' U ∩ (fun w=>(w.2.1.1,c30rCornerAngularFoot (c30rJointReg κ w))) ⁻¹' U

theorem c30r_full_parameter_center_and_scale_ratio_cut_preserves_true_joint_smoothness
    (G:ℝ→C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ:ℝ) (χ:ℝ→ℝ) (cs:ContDiff ℝ ∞ χ)
    (U:Set C30RJointDomain) (uo:IsOpen U) (reg:∀ i j,ContDiffOn ℝ ∞ (fun x=>G x.1 x.2 i j) U) :
    IsOpen (c30rJointGeomRoom κ U) ∧
    ∀ i j,ContDiffOn ℝ ∞ (fun w=>c30rJointSameCut G κ χ w i j) (c30rJointGeomRoom κ U) := by
  let O:=c30rJointGeomRoom κ U
  let F:=fun w:C30RJointParameter=>c30rCornerScaledFrame κ (fun a=>w.2.2.2 a)
  have evs (i:Ix4) : ContDiff ℝ ∞ (fun w:C30RJointParameter=>w.2.2.2 i) :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have ev : ContDiff ℝ ∞ (c30rJointReg κ) := by
    apply contDiff_pi.mpr; intro i
    fin_cases i <;> simp [c30rJointReg,c30rCornerRegEvent,c30rCornerScaledMap] <;> fun_prop
  have foot : ContDiff ℝ ∞ c30rCornerAngularFoot := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [c30rCornerAngularFoot] <;> fun_prop
  have hs : ContDiff ℝ ∞ (fun w:C30RJointParameter=>w.2.1.1) := by fun_prop
  have jE := hs.prodMk ev
  have jF := hs.prodMk (foot.comp ev)
  have oo : IsOpen O := (uo.preimage jE.continuous).inter (uo.preimage jF.continuous)
  have fr (i j:Ix4) : ContDiff ℝ ∞ (fun w=>F w i j) := by
    fin_cases i <;> fin_cases j <;> simp [F,c30rCornerScaledFrame] <;> fun_prop
  have orig (i j:Ix4) : ContDiffOn ℝ ∞ (fun w=>G w.2.1.1 (c30rJointReg κ w) i j) O :=
    (reg i j).comp jE.contDiffOn (fun _ h=>h.1)
  have tr (i j:Ix4) : ContDiffOn ℝ ∞ (fun w=>G w.2.1.1 (c30rCornerAngularFoot (c30rJointReg κ w)) i j) O :=
    (reg i j).comp jF.contDiffOn (fun _ h=>h.2)
  have pull (H:C30RJointMetricFamily) (s:∀ i j,ContDiffOn ℝ ∞ (fun w=>H w i j) O) (i j:Ix4) :
      ContDiffOn ℝ ∞ (fun w=>((F w).transpose*H w*F w) i j) O := by
    have l (i j) : ContDiffOn ℝ ∞ (fun w=>((F w).transpose*H w) i j) O :=
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ (fun k w=>F w k i*H w k j)
        (fun k _=>(fr k i).contDiffOn.mul (s k j))
    exact actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ
      (fun k w=>((F w).transpose*H w) i k*F w k j) (fun k _=>(l i k).mul (fr k j).contDiffOn)
  have cχ := (cs.comp (evs 1)).contDiffOn (s:=O)
  refine ⟨oo,?_⟩;intro i j
  exact ((contDiffOn_const.sub cχ).mul (pull (fun w=>G w.2.1.1 (c30rCornerAngularFoot (c30rJointReg κ w))) tr i j)).add
    (cχ.mul (pull (fun w=>G w.2.1.1 (c30rJointReg κ w)) orig i j))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_full_parameter_center_and_scale_ratio_cut_preserves_true_joint_smoothness
