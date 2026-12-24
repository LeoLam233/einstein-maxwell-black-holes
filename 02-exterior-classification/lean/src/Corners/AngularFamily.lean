import C30RSeat03CornerCutEstimate
import C30RSeat03CornerCutRead
open Set Filter Function Metric Matrix
open scoped Topology BigOperators ContDiff Matrix
namespace EMClassification.Tod4
noncomputable section
/-- Variable physical center (y¹,y²) stays before the amplitude and the event;
it is differentiated for estimates, never in any of the four divergence slots. -/
abbrev C30RAngularParameter := ℝ × (ℝ×ℝ) × ℝ × SpaceTimeModel
abbrev C30RAngularMetricFamily := C30RAngularParameter→Matrix Ix4 Ix4 ℝ
def c30rAngularSlope (L p:ℝ) (w:C30RAngularParameter) : ℝ :=
  c30rCornerParamSlope L p (w.1,w.2.2)
def c30rAngularPressure (M : C30RAngularMetricFamily) (L p : ℝ) (w : C30RAngularParameter) : ℝ :=
  let q := (M w)⁻¹
  let b := c30rAngularSlope L p w
  (-(q 0 0)+2*q 0 1*b-q 1 1*b^2)
def c30rAngularFlux (M : C30RAngularMetricFamily) (L p : ℝ) (i : Ix4) (w : C30RAngularParameter) : ℝ :=
  let q := (M w)⁻¹
  Real.sqrt (-(M w).det)*(q i 1*c30rAngularSlope L p w-q i 0)/Real.sqrt (c30rAngularPressure M L p w)
def c30rAngularMean (M : C30RAngularMetricFamily) (L p : ℝ) (w : C30RAngularParameter) : ℝ :=
  (∑ i:Ix4,(fderiv ℝ (c30rAngularFlux M L p i) w) (0,0,0,eAxis i))/Real.sqrt (-(M w).det)
def c30rAngularRoom (M : C30RAngularMetricFamily) (L p : ℝ) (O : Set C30RAngularParameter) :
    Set C30RAngularParameter := {w | w∈O ∧ 0<w.2.2.2 1 ∧ (M w).det<0 ∧ 0<c30rAngularPressure M L p w}

/-- Eliminate the free inverse and first-derivative budgets for a joint
covariant metric family. In the cutoff application below, all coefficients are
the explicit interpolation of the *original* metric at two physical events. -/
theorem c30r_varying_centers_share_smooth_full_metric_pressure_flux_and_native_derivative
    (M : C30RAngularMetricFamily) (L p : ℝ) (O : Set C30RAngularParameter) (oo : IsOpen O)
    (ms : ∀ i j,ContDiffOn ℝ ∞ (fun w=>M w i j) O) :
    let R := c30rAngularRoom M L p O
    IsOpen R ∧ (∀ i,ContDiffOn ℝ ∞ (c30rAngularFlux M L p i) R) ∧ ContDiffOn ℝ ∞ (c30rAngularMean M L p) R := by
  intro R
  let x := fun w:C30RAngularParameter=>w.2.2.2 1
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
  have b : ContDiffOn ℝ ∞ (c30rAngularSlope L p) V :=
    (contDiffOn_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).mul powS
  have ps : ContDiffOn ℝ ∞ (c30rAngularPressure M L p) V :=
    ((qs 0 0).neg.add ((contDiffOn_const.mul (qs 0 1)).mul b)).sub ((qs 1 1).mul (b.pow 2))
  have rv : R⊆V := fun w h=>⟨h.1,h.2.1,h.2.2.1⟩
  have ro : IsOpen R := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    have v : w∈V := rv hw
    have sp : 0<c30rAngularPressure M L p w := hw.2.2.2
    filter_upwards [vo.mem_nhds v,(ps.continuousOn.continuousAt (vo.mem_nhds v)).eventually (lt_mem_nhds sp)] with q m p0
    exact ⟨m.1,m.2.1,m.2.2,p0⟩
  have den : ContDiffOn ℝ ∞ (fun w=>Real.sqrt (-(M w).det)) R :=
    ((ds.mono (rv.trans sub)).neg).sqrt (fun w h=>neg_ne_zero.mpr (show (M w).det<0 from h.2.2.1).ne)
  have pr := (ps.mono rv).sqrt (fun w h=>(show 0<c30rAngularPressure M L p w from h.2.2.2).ne')
  have F (i:Ix4) : ContDiffOn ℝ ∞ (c30rAngularFlux M L p i) R :=
    (den.mul ((((qs i 1).mono rv).mul (b.mono rv)).sub ((qs i 0).mono rv))).div pr
      (fun w h=>Real.sqrt_ne_zero'.mpr h.2.2.2)
  have D (i:Ix4) : ContDiffOn ℝ ∞ (fun w=>(fderiv ℝ (c30rAngularFlux M L p i) w) ((0,0,0,eAxis i):C30RAngularParameter)) R :=
    ((F i).fderiv_of_isOpen ro (m:=∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨ro,F,?_⟩
  exact (actualGraph_smooth_sum_of_native_coefficients_on_exact_room R Finset.univ _ (fun i _=>D i)).div den
    (fun w h=>Real.sqrt_ne_zero'.mpr (neg_pos.mpr h.2.2.1))


def c30rAngReg (κ:ℝ) (w:C30RAngularParameter) : C30RCornerCoord :=
  c30rCornerRegEvent κ w.2.1.1 w.2.1.2 (w.1,w.2.2)
def c30rAngularSameCut (G:C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ:ℝ) (χ:ℝ→ℝ) : C30RAngularMetricFamily :=
  fun w=>c30rCornerRatioCut G κ w.2.1.1 w.2.1.2 χ (w.1,w.2.2)
def c30rAngGeomRoom (κ:ℝ) (U:Set C30RCornerCoord) : Set C30RAngularParameter :=
  c30rAngReg κ ⁻¹' U ∩ c30rAngReg κ ⁻¹' (c30rCornerAngularFoot ⁻¹' U)

theorem c30r_covariant_ratio_cut_is_jointly_smooth_in_every_original_center_and_scale
    (G:C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ:ℝ) (χ:ℝ→ℝ) (cs:ContDiff ℝ ∞ χ)
    (U:Set C30RCornerCoord) (uo:IsOpen U) (reg:∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U) :
    IsOpen (c30rAngGeomRoom κ U) ∧
    ∀ i j,ContDiffOn ℝ ∞ (fun w=>c30rAngularSameCut G κ χ w i j) (c30rAngGeomRoom κ U) := by
  let O:=c30rAngGeomRoom κ U
  let F:=fun w:C30RAngularParameter=>c30rCornerScaledFrame κ (fun a=>w.2.2.2 a)
  have evs (i:Ix4) : ContDiff ℝ ∞ (fun w:C30RAngularParameter=>w.2.2.2 i) :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have ev : ContDiff ℝ ∞ (c30rAngReg κ) := by
    apply contDiff_pi.mpr; intro i
    fin_cases i <;> simp [c30rAngReg,c30rCornerRegEvent,c30rCornerScaledMap] <;> fun_prop
  have foot : ContDiff ℝ ∞ c30rCornerAngularFoot := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [c30rCornerAngularFoot] <;> fun_prop
  have oo : IsOpen O := (uo.preimage ev.continuous).inter ((uo.preimage foot.continuous).preimage ev.continuous)
  have fr (i j:Ix4) : ContDiff ℝ ∞ (fun w=>F w i j) := by
    fin_cases i <;> fin_cases j <;> simp [F,c30rCornerScaledFrame] <;> fun_prop
  have orig (i j:Ix4) : ContDiffOn ℝ ∞ (fun w=>G (c30rAngReg κ w) i j) O :=
    (reg i j).comp ev.contDiffOn (fun _ h=>h.1)
  have tr (i j:Ix4) : ContDiffOn ℝ ∞ (fun w=>G (c30rCornerAngularFoot (c30rAngReg κ w)) i j) O :=
    (reg i j).comp (foot.comp ev).contDiffOn (fun _ h=>h.2)
  have pull (H:C30RAngularMetricFamily) (s:∀ i j,ContDiffOn ℝ ∞ (fun w=>H w i j) O) (i j:Ix4) :
      ContDiffOn ℝ ∞ (fun w=>((F w).transpose*H w*F w) i j) O := by
    have l (i j) : ContDiffOn ℝ ∞ (fun w=>((F w).transpose*H w) i j) O :=
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ (fun k w=>F w k i*H w k j)
        (fun k _=>(fr k i).contDiffOn.mul (s k j))
    exact actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ
      (fun k w=>((F w).transpose*H w) i k*F w k j) (fun k _=>(l i k).mul (fr k j).contDiffOn)
  have cχ := (cs.comp (evs 1)).contDiffOn (s:=O)
  refine ⟨oo,?_⟩;intro i j
  exact ((contDiffOn_const.sub cχ).mul (pull (fun w=>G (c30rCornerAngularFoot (c30rAngReg κ w))) tr i j)).add
    (cχ.mul (pull (fun w=>G (c30rAngReg κ w)) orig i j))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_covariant_ratio_cut_is_jointly_smooth_in_every_original_center_and_scale
