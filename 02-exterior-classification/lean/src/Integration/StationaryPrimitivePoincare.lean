import integration_tod3.StationaryPrimitiveIntegralRead
import integration_tod3.StationaryPrimitiveRadial
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual degree-two Poincaré on a convex open chart. The lower
degree Poincaré lemma is not assumed to apply to a two-form. The
local primitive is a concrete radial integral on the same θ-field. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def thetaKernelDom (o : E) (U : Set E) : Set (E×ℝ) :=
  {p | thetaRay o p.1 p.2∈U}

def actualRadialOne (B : E→TwoCLM E) (o x : E) : E→L[ℝ] ℝ :=
  ∫ t in (0:ℝ)..1,thetaKernel B o x t

theorem thetaRay_convex (U : Set E) (hU : Convex ℝ U)
    (o x : E) (ho : o∈U) (hx : x∈U) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    thetaRay o x t∈U := by
  have h := hU ho hx (a:=1-t) (b:=t) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  convert h using 1
  unfold thetaRay
  rw [smul_sub,sub_smul,one_smul]
  abel

theorem thetaKernel_joint_regular (B : E→TwoCLM E) (o : E) (U : Set E)
    (hBo : ContDiffOn ℝ 1 B U) :
    ContDiffOn ℝ 1 (fun p : E×ℝ=>thetaKernel B o p.1 p.2) (thetaKernelDom o U) := by
  have hR : ContDiff ℝ 1 (fun p : E×ℝ=>thetaRay o p.1 p.2) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hC : ContDiffOn ℝ 1 (fun p : E×ℝ=>B (thetaRay o p.1 p.2)) (thetaKernelDom o U) :=
    hBo.comp hR.contDiffOn (fun _ h=>h)
  have hX : ContDiff ℝ 1 (fun p : E×ℝ=>p.1-o) := contDiff_fst.sub contDiff_const
  exact contDiff_snd.contDiffOn.smul (hC.clm_apply hX.contDiffOn)

theorem thetaKernel_joint_open (o : E) (U : Set E) (hU : IsOpen U) :
    IsOpen (thetaKernelDom o U) := by
  have hR : Continuous (fun p : E×ℝ=>thetaRay o p.1 p.2) := by unfold thetaRay; fun_prop
  exact hU.preimage hR

theorem thetaKernelD_joint_continuous (B : E→TwoCLM E) (o : E) (U : Set E)
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) :
    ContinuousOn (fun p : E×ℝ=>thetaKernelD B o p.1 p.2) (thetaKernelDom o U) := by
  let K : E×ℝ→E→L[ℝ] ℝ := fun p=>thetaKernel B o p.1 p.2
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hK : ContDiffOn ℝ 1 K (thetaKernelDom o U) := thetaKernel_joint_regular B o U hB
  have hVo := thetaKernel_joint_open o U hU
  have hDiff := hK.continuousOn_fderiv_of_isOpen hVo le_rfl
  have hC : ContinuousOn (fun p : E×ℝ=>(fderiv ℝ K p).comp L) (thetaKernelDom o U) :=
    hDiff.clm_comp continuousOn_const
  refine hC.congr (fun p hp=>?_ )
  have hLin : HasFDerivAt (fun y : E=>(y,p.2)) L p.1 := by
    exact (hasFDerivAt_id (𝕜:=ℝ) p.1).prodMk (hasFDerivAt_const (𝕜:=ℝ) p.2 p.1)
  have hd : DifferentiableAt ℝ K p := ((hK p hp).contDiffAt (hVo.mem_nhds hp)).differentiableAt one_ne_zero
  have hr : thetaRay o p.1 p.2∈U := hp
  have hBd : DifferentiableAt ℝ B (thetaRay o p.1 p.2) :=
    ((hB _ hr).contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero
  have h1 := hd.hasFDerivAt.comp p.1 hLin
  have h2 := actual_thetaKernel_derivative B o p.1 p.2 hBd
  exact h2.unique h1

theorem actual_local_two_form_Poincare [FiniteDimensional ℝ E] (B : E→TwoCLM E) (U : Set E) (o : E)
    (hU : IsOpen U) (hConv : Convex ℝ U) (ho : o∈U)
    (hBo : ContDiffOn ℝ 1 B U)
    (hs : ∀ y∈U,∀ u v,B y u v= -B y v u)
    (hc : ∀ y∈U,∀ a b c, fderiv ℝ B y a b c+fderiv ℝ B y b c a+fderiv ℝ B y c a b=0) :
    ∀ x∈U,DifferentiableAt ℝ (actualRadialOne B o) x ∧
      ∀ u v,fderiv ℝ (actualRadialOne B o) x u v-
        fderiv ℝ (actualRadialOne B o) x v u=B x u v := by
  intro x hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := ε/2
  have hr : 0<r := half_pos hε
  have hbox : Metric.closedBall x r ×ˢ Icc (0:ℝ) 1 ⊆ thetaKernelDom o U := by
    intro p hp
    have hy : p.1∈U := hball
      (Metric.closedBall_subset_ball (half_lt_self hε) hp.1)
    exact thetaRay_convex U hConv o p.1 ho hy p.2 hp.2
  have hKd := thetaKernelD_joint_continuous B o U hU hBo
  have hKf := (thetaKernel_joint_regular B o U hBo).continuousOn
  have hDeriv : HasFDerivAt (actualRadialOne B o)
      (∫ t in (0:ℝ)..1,thetaKernelD B o x t) x :=
    actual_interval_derivative_compact_box (thetaKernel B o) (thetaKernelD B o) x r hr
      (hKf.mono hbox) (hKd.mono hbox) (by
        intro y hy t ht
        have H : (y,t)∈thetaKernelDom o U := hbox ⟨Metric.ball_subset_closedBall hy,ht⟩
        have h : thetaRay o y t∈U := H
        exact actual_thetaKernel_derivative B o y t
          (((hBo _ h).contDiffAt (hU.mem_nhds h)).differentiableAt one_ne_zero))
  refine ⟨hDeriv.differentiableAt,?_⟩
  intro u v
  let A := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E→L[ℝ] ℝ) u)
  let B' := (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (E→L[ℝ] ℝ) v)
  let L := A-B'
  have hcont : ContinuousOn (thetaKernelD B o x) (Icc (0:ℝ) 1) :=
    hKd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>
      hbox ⟨Metric.mem_closedBall_self hr.le,ht⟩)
  have hStr : IntervalIntegrable (fun t=>L (thetaKernelD B o x t)) volume (0:ℝ) 1 :=
    (L.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  have hD : ∀ t∈uIcc (0:ℝ) 1, HasDerivAt
      (fun q=>q^2*B (thetaRay o x q) u v) (L (thetaKernelD B o x t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hh := thetaRay_convex U hConv o x ho hx t ht
    exact actual_thetaKernel_radial_trace_derivative B o x u v t
      (((hBo _ hh).contDiffAt (hU.mem_nhds hh)).differentiableAt one_ne_zero)
      ((show ∀ᶠ y in 𝓝 (thetaRay o x t),y∈U from hU.mem_nhds hh).mono (fun y hy=>hs y hy)) (hc _ hh)
  rw [hDeriv.fderiv]
  change L (∫ t in (0:ℝ)..1,thetaKernelD B o x t)=B x u v
  rw [actual_continuous_CLM_interval_read (E:=E) (B:=E→L[ℝ] ℝ) (thetaKernelD B o x) L hcont,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hStr]
  simp [thetaRay]

#print axioms thetaKernelD_joint_continuous
#print axioms actual_local_two_form_Poincare
end
end EMClassification.Tod3.StationaryPrimitive

