import TOD2_NORM_KILLING_COMM_R4
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6

/-! Pull the true ambient Levi-Civita curvature to the actual initial
immersion. Both derivatives of the immersion itself are retained
until mixed symmetry cancels them. This is the not-just-symbolic
Gauss–Codazzi starting point for C30R L344–354. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 3400000
local notation "F" => SpaceTimeModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normCutPullNabla (G : Cov2) (j V : E→F) (x A : E) : F :=
  fderiv ℝ V x A+chartGamma G (j x) (fderiv ℝ j x A) (V x)

def normCutLine (x A : E) (s : ℝ) : E := x+s • A

theorem normCutLine_jet (x A : E) : HasDerivAt (normCutLine x A) A 0 := by
  unfold normCutLine
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add x)

theorem norm_cut_line_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E→Y) {x A : E} (h : DifferentiableAt ℝ f x) :
    HasDerivAt (f∘normCutLine x A) (fderiv ℝ f x A) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (normCutLine_jet x A)
    (show x=normCutLine x A 0 by simp [normCutLine])

theorem norm_cut_exact_pulled_gamma_derivative (G : Cov2) (j V : E→F) (x A B : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hv : DifferentiableAt ℝ V x) :
    fderiv ℝ (fun y=>chartGamma G (j y) (fderiv ℝ j y B) (V y)) x A=
      fderiv ℝ (chartGamma G) (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (V x)+
      chartGamma G (j x) (fderiv ℝ (fderiv ℝ j) x A B) (V x)+
      chartGamma G (j x) (fderiv ℝ j x B) (fderiv ℝ V x A) := by
  let r := normCutLine x A
  have r0 : r 0=x := by simp [r,normCutLine]
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have jD := hj.differentiableAt (by decide)
  have k := (norm_cut_line_derivative (fderiv ℝ j) (A:=A) dJ).clm_apply (hasDerivAt_const (0:ℝ) B)
  simp only [map_zero,add_zero] at k
  have hC := M.gamma_deriv (norm_cut_line_derivative j (A:=A) jD)
    (show (j∘r) 0=j x from congrArg j r0) k (norm_cut_line_derivative V (A:=A) hv)
  have rzero : normCutLine x A 0=x := r0
  simp only [Function.comp_apply,rzero] at hC
  have dg : DifferentiableAt ℝ (fun y:E=>chartGamma G (j y)) x := by
    exact DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ jD
  have d : DifferentiableAt ℝ (fun y=>chartGamma G (j y) (fderiv ℝ j y B) (V y)) x :=
    (dg.clm_apply (dJ.clm_apply (differentiableAt_const B))).clm_apply hv
  exact (norm_cut_line_derivative _ (A:=A) d).unique hC

theorem norm_cut_exact_pulled_nabla_derivative (G : Cov2) (j V : E→F) (x A B : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hv : ContDiffAt ℝ (1+1) V x) :
    fderiv ℝ (fun y=>normCutPullNabla G j V y B) x A=
      fderiv ℝ (fderiv ℝ V) x A B+
      fderiv ℝ (chartGamma G) (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (V x)+
      chartGamma G (j x) (fderiv ℝ (fderiv ℝ j) x A B) (V x)+
      chartGamma G (j x) (fderiv ℝ j x B) (fderiv ℝ V x A) := by
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dV : DifferentiableAt ℝ (fderiv ℝ V) x := (hv.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hV := hv.differentiableAt (by decide)
  have dg : DifferentiableAt ℝ (fun y:E=>chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ (hj.differentiableAt (by decide))
  have d : DifferentiableAt ℝ (fun y=>chartGamma G (j y) (fderiv ℝ j y B) (V y)) x :=
    (dg.clm_apply (dJ.clm_apply (differentiableAt_const B))).clm_apply hV
  have U := (norm_cut_line_derivative (fderiv ℝ V) (A:=A) dV).clm_apply (hasDerivAt_const (0:ℝ) B)
  simp only [map_zero,add_zero] at U
  have Q := norm_cut_line_derivative _ (A:=A) d
  rw [norm_cut_exact_pulled_gamma_derivative G j V x A B M hj hV] at Q
  have D : DifferentiableAt ℝ (fun y=>normCutPullNabla G j V y B) x :=
    (dV.clm_apply (differentiableAt_const B)).add d
  have W := U.add Q
  change HasDerivAt ((fun y=>normCutPullNabla G j V y B) ∘ normCutLine x A) _ 0 at W
  have eq := (norm_cut_line_derivative _ (A:=A) D).unique W
  exact eq.trans (by abel)

theorem norm_cut_actual_ambient_curvature_pullback (G : Cov2) (j V : E→F) (x A B : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hv : ContDiffAt ℝ (1+1) V x) :
    normCutPullNabla G j (fun y=>normCutPullNabla G j V y B) x A-
      normCutPullNabla G j (fun y=>normCutPullNabla G j V y A) x B=
      normChartCurvature G (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (V x) := by
  have q (A B : E) :
      normCutPullNabla G j (fun y=>normCutPullNabla G j V y B) x A=
      fderiv ℝ (fderiv ℝ V) x A B+
      fderiv ℝ (chartGamma G) (j x) (fderiv ℝ j x A) (fderiv ℝ j x B) (V x)+
      chartGamma G (j x) (fderiv ℝ (fderiv ℝ j) x A B) (V x)+
      chartGamma G (j x) (fderiv ℝ j x B) (fderiv ℝ V x A)+
      chartGamma G (j x) (fderiv ℝ j x A) (fderiv ℝ V x B)+
      chartGamma G (j x) (fderiv ℝ j x A) (chartGamma G (j x) (fderiv ℝ j x B) (V x)) := by
    change fderiv ℝ (fun y=>normCutPullNabla G j V y B) x A+
      chartGamma G (j x) (fderiv ℝ j x A) (normCutPullNabla G j V x B)=_
    rw [norm_cut_exact_pulled_nabla_derivative G j V x A B M hj hv]
    unfold normCutPullNabla
    rw [map_add]
    abel
  rw [q,q,hj.isSymmSndFDerivAt (by simp;decide) A B,hv.isSymmSndFDerivAt (by simp;decide) A B]
  unfold normChartCurvature
  abel

end
end EMClassification
#print axioms EMClassification.norm_cut_exact_pulled_gamma_derivative
#print axioms EMClassification.norm_cut_actual_ambient_curvature_pullback
