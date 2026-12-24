import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-! True coordinate Killing transport preparation on a real metric
chart, with the same Levi-Civita connection as the physical C30R
curvature. No new assumptions on derivatives of the ambient metric. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel

def normChartNabla (G : Cov2) (V : E→E) (x A : E) : E :=
  fderiv ℝ V x A+chartGamma G x A (V x)

def normChartNablaTwo (G : Cov2) (V : E→E) (x A B : E) : E :=
  normChartNabla G (fun y=>normChartNabla G V y B) x A-
    normChartNabla G V x (chartGamma G x A B)

def normChartCurvature (G : Cov2) (x A B C : E) : E :=
  fderiv ℝ (chartGamma G) x A B C-fderiv ℝ (chartGamma G) x B A C+
    chartGamma G x A (chartGamma G x B C)-chartGamma G x B (chartGamma G x A C)

def normKillingNear (G : Cov2) (V : E→E) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ A B,chartB G y (normChartNabla G V y A) B+
      chartB G y A (normChartNabla G V y B)=0

def normChartLine (x A : E) (s : ℝ) : E := x+s • A

theorem normChartLine_jet (x A : E) : HasDerivAt (normChartLine x A) A 0 := by
  unfold normChartLine
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add x)

theorem norm_chart_line_differentiates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) {x : E} (A : E) (h : DifferentiableAt ℝ f x) :
    HasDerivAt (f∘normChartLine x A) (fderiv ℝ f x A) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (normChartLine_jet x A)
    (show x=normChartLine x A 0 by simp [normChartLine])

theorem norm_chart_nabla_regular {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : ContDiffAt ℝ (1+1) V x) (B : E) :
    DifferentiableAt ℝ (fun y=>normChartNabla G V y B) x :=
  (((reg.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by decide)).add
    ((h.Γ.clm_apply (differentiableAt_const B)).clm_apply (reg.differentiableAt (by decide)))

theorem norm_actual_gamma_field_derivative {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : DifferentiableAt ℝ V x) (A B : E) :
    fderiv ℝ (fun y=>chartGamma G y B (V y)) x A =
      fderiv ℝ (chartGamma G) x A B (V x)+chartGamma G x B (fderiv ℝ V x A) := by
  let l := normChartLine x A
  have l0 : l 0=x := by simp [l,normChartLine]
  have d := h.gamma_deriv (normChartLine_jet x A) l0 (hasDerivAt_const (0:ℝ) B)
    (norm_chart_line_differentiates V A reg)
  rw [show (V∘l) 0=V x from congrArg V l0,map_zero] at d
  simp only [zero_apply,add_zero] at d
  have C : DifferentiableAt ℝ (fun y=>chartGamma G y B (V y)) x :=
    (h.Γ.clm_apply (differentiableAt_const B)).clm_apply reg
  exact (norm_chart_line_differentiates _ A C).unique d

theorem norm_actual_nabla_field_derivative {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : ContDiffAt ℝ (1+1) V x) (A B : E) :
    fderiv ℝ (fun y=>normChartNabla G V y B) x A=
      fderiv ℝ (fderiv ℝ V) x A B+
      fderiv ℝ (chartGamma G) x A B (V x)+chartGamma G x B (fderiv ℝ V x A) := by
  have q : DifferentiableAt ℝ (fderiv ℝ V) x := (reg.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have C : DifferentiableAt ℝ (fun y=>chartGamma G y B (V y)) x :=
    (h.Γ.clm_apply (differentiableAt_const B)).clm_apply (reg.differentiableAt (by decide))
  let l := normChartLine x A
  have U := (norm_chart_line_differentiates (fderiv ℝ V) A q).clm_apply (hasDerivAt_const (0:ℝ) B)
  simp only [map_zero,add_zero] at U
  have W := norm_chart_line_differentiates (fun y=>chartGamma G y B (V y)) A C
  rw [norm_actual_gamma_field_derivative h (reg.differentiableAt (by decide)) A B] at W
  have S := (norm_chart_line_differentiates (fun y=>normChartNabla G V y B) A
    (norm_chart_nabla_regular h reg B)).unique (U.add W)
  rw [S]
  abel

theorem norm_actual_ricci_commutator {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : ContDiffAt ℝ (1+1) V x) (A B : E) :
    normChartNablaTwo G V x A B-normChartNablaTwo G V x B A=
      normChartCurvature G x A B (V x) := by
  unfold normChartNablaTwo
  have H (A B : E) : normChartNabla G (fun y=>normChartNabla G V y B) x A=
      fderiv ℝ (fderiv ℝ V) x A B+
      fderiv ℝ (chartGamma G) x A B (V x)+chartGamma G x B (fderiv ℝ V x A)+
      chartGamma G x A (fderiv ℝ V x B)+chartGamma G x A (chartGamma G x B (V x)) := by
    change fderiv ℝ (fun y=>normChartNabla G V y B) x A+
      chartGamma G x A (normChartNabla G V x B)=_
    rw [norm_actual_nabla_field_derivative h reg A B]
    unfold normChartNabla
    rw [map_add]
    abel
  rw [H,H,h.torsion A B,reg.isSymmSndFDerivAt (by simp;decide) A B]
  unfold normChartCurvature
  abel

end
end EMClassification
#print axioms EMClassification.norm_actual_gamma_field_derivative
#print axioms EMClassification.norm_actual_nabla_field_derivative
#print axioms EMClassification.norm_actual_ricci_commutator
