import C30RSeat03CornerRescale
import C30RSeat03CornerFlux
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix ContDiff
namespace EMClassification.Tod4
noncomputable section
/-- (scale, independently variable amplitude e^p, physical scaled chart event).
The amplitude is separated before differentiating in e; e^p is not C¹ at zero. -/
abbrev C30RCornerParameter := ℝ × ℝ × SpaceTimeModel

def c30rCornerRegEvent (κ y₁ y₂ : ℝ) (w : C30RCornerParameter) : C30RCornerCoord :=
  c30rCornerScaledMap κ y₁ y₂ w.1 (fun i => w.2.2 i)

def c30rCornerParamMetric (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ : ℝ)
    (w : C30RCornerParameter) : Matrix Ix4 Ix4 ℝ :=
  c30rCornerScaledMetric G κ y₁ y₂ w.1 (fun i=>w.2.2 i)

def c30rCornerParamSlope (L p : ℝ) (w : C30RCornerParameter) : ℝ :=
  -(L*p)*w.2.1*(w.2.2 1)^(p-1)

def c30rCornerParamPressure (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ)
    (w : C30RCornerParameter) : ℝ :=
  let q := (c30rCornerParamMetric G κ y₁ y₂ w)⁻¹
  let b := c30rCornerParamSlope L p w
  (-(q 0 0)+2*q 0 1*b-q 1 1*b^2)

def c30rCornerParamFlux (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ)
    (i : Ix4) (w : C30RCornerParameter) : ℝ :=
  let g := c30rCornerParamMetric G κ y₁ y₂ w
  let q := g⁻¹
  Real.sqrt (-g.det)*(q i 1*c30rCornerParamSlope L p w-q i 0)/
    Real.sqrt (c30rCornerParamPressure G κ y₁ y₂ L p w)

/-- All four true derivatives, including the time derivative in a nonstationary
cutoff chart.  This is the signed curvature, not a prescribed curvature error. -/
def c30rCornerParamMean (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ)
    (w : C30RCornerParameter) : ℝ :=
  (∑ i : Ix4, (fderiv ℝ (c30rCornerParamFlux G κ y₁ y₂ L p i) w) (0,0,eAxis i)) /
    Real.sqrt (-(c30rCornerParamMetric G κ y₁ y₂ w).det)

theorem c30r_corner_regular_event_and_frame_are_smooth (κ y₁ y₂ : ℝ) :
    ContDiff ℝ ∞ (c30rCornerRegEvent κ y₁ y₂) ∧
    ∀ i j : Ix4,ContDiff ℝ ∞ (fun w:C30RCornerParameter=>c30rCornerScaledFrame κ (fun a=>w.2.2 a) i j) := by
  have b (i : Ix4) : ContDiff ℝ ∞ (fun w:C30RCornerParameter=>w.2.2 i) :=
    ((show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4 => ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_snd))
  constructor
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [c30rCornerRegEvent,c30rCornerScaledMap] <;> fun_prop
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [c30rCornerScaledFrame] <;> fun_prop

theorem c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ : ℝ) (U : Set C30RCornerCoord)
    (O : Set C30RCornerParameter)
    (reg : ∀ i j, ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (where_ : MapsTo (c30rCornerRegEvent κ y₁ y₂) O U) :
    ∀ i j : Ix4, ContDiffOn ℝ ∞ (fun w => c30rCornerParamMetric G κ y₁ y₂ w i j) O := by
  obtain ⟨ev,fr⟩ := c30r_corner_regular_event_and_frame_are_smooth κ y₁ y₂
  let F := fun w:C30RCornerParameter=>c30rCornerScaledFrame κ (fun i=>w.2.2 i)
  let M := fun w:C30RCornerParameter=>G (c30rCornerRegEvent κ y₁ y₂ w)
  have m (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>M w i j) O := (reg i j).comp ev.contDiffOn where_
  have left (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>((F w).transpose*M w) i j) O := by
    apply actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ
      (fun a w=>F w a i*M w a j)
    intro a _; exact (fr a i).contDiffOn.mul (m a j)
  intro i j
  apply actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ
    (fun a w=>((F w).transpose*M w) i a*F w a j)
  intro a _; exact (left i a).mul (fr a j).contDiffOn

/-- This gives the regularity needed for the O(e) comparison directly for
the signed four-divergence in the scaled collar, using only the smooth *regular*
metric coefficients, det and the native conormal pressure where they are defined. -/
theorem c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ) (U : Set C30RCornerCoord)
    (O : Set C30RCornerParameter) (oo : IsOpen O)
    (reg : ∀ i j, ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (where_ : MapsTo (c30rCornerRegEvent κ y₁ y₂) O U)
    (radius : ∀ w∈O,0<w.2.2 1)
    (det : ∀ w∈O,(c30rCornerParamMetric G κ y₁ y₂ w).det<0)
    (sp : ∀ w∈O,0<c30rCornerParamPressure G κ y₁ y₂ L p w) :
    ContDiffOn ℝ ∞ (c30rCornerParamPressure G κ y₁ y₂ L p) O ∧
    (∀ i, ContDiffOn ℝ ∞ (c30rCornerParamFlux G κ y₁ y₂ L p i) O) ∧
    ContDiffOn ℝ ∞ (c30rCornerParamMean G κ y₁ y₂ L p) O := by
  let M := c30rCornerParamMetric G κ y₁ y₂
  have ms := c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero G κ y₁ y₂ U O reg where_
  have q (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>(M w)⁻¹ i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O M ms (fun w h => (det w h).ne) i j
  have r : ContDiffOn ℝ ∞ (fun w:C30RCornerParameter => w.2.2 1) O :=
    ((show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have powS : ContDiffOn ℝ ∞ (fun w:C30RCornerParameter=>(w.2.2 1)^(p-1)) O := by
    apply (((r.log (fun w hw=>(radius w hw).ne')).mul (contDiffOn_const (c:=p-1))).exp).congr
    intro w hw; exact Real.rpow_def_of_pos (radius w hw) _
  have b : ContDiffOn ℝ ∞ (c30rCornerParamSlope L p) O :=
    (contDiffOn_const.mul (contDiff_fst.comp contDiff_snd).contDiffOn).mul powS
  have P : ContDiffOn ℝ ∞ (c30rCornerParamPressure G κ y₁ y₂ L p) O :=
    ((q 0 0).neg.add ((contDiffOn_const.mul (q 0 1)).mul b)).sub ((q 1 1).mul (b.pow 2))
  have sqrtP := P.sqrt (fun w hw => (sp w hw).ne')
  have density : ContDiffOn ℝ ∞ (fun w=>Real.sqrt (-(M w).det)) O :=
    (actualMatrix_det_contDiffOn O M ms).neg.sqrt (fun w hw=>neg_ne_zero.mpr (det w hw).ne)
  have F (i : Ix4) : ContDiffOn ℝ ∞ (c30rCornerParamFlux G κ y₁ y₂ L p i) O :=
    (density.mul (((q i 1).mul b).sub (q i 0))).div sqrtP (fun w hw=>Real.sqrt_ne_zero'.mpr (sp w hw))
  have D (i : Ix4) : ContDiffOn ℝ ∞
      (fun w=>(fderiv ℝ (c30rCornerParamFlux G κ y₁ y₂ L p i) w) ((0,0,eAxis i):C30RCornerParameter)) O :=
    ((F i).fderiv_of_isOpen oo (m:=∞) (by simp)).clm_apply contDiffOn_const
  have sum : ContDiffOn ℝ ∞
      (fun w=>∑ i : Ix4, (fderiv ℝ (c30rCornerParamFlux G κ y₁ y₂ L p i) w)
        ((0,0,eAxis i):C30RCornerParameter)) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ _ (fun i _=>D i)
  exact ⟨P,F,sum.div density (fun w hw=>Real.sqrt_ne_zero'.mpr (neg_pos.mpr (det w hw)))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
