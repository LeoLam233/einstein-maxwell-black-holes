import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_PRINCIPAL_REDUCTION_R2
import TOD2_NORM_ACTUAL_HARMONIC_DENSITIZED_INVERSE_DERIVATIVE_R2
import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2

/-! Exact time variation of the original Christoffel symbols
before passing to their transverse jets. The inverse term is the
actual -Q P Q, and there is only one derivative on P in the
second term. -/
namespace EMClassification.WedgeEdge
open Set Filter
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryRicci
open EMClassification.KNConverse EMClassification.ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualMetricTimeVariation (g:Cov2) : Cov2 :=
  fun x=>matrixChartPartial g x 0

theorem gnc_actual_original_inverse_time_variation_exact
    (g:Cov2) (x:SpaceTimeModel) (kind:(g x).det<0)
    (G:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (i j:Ix4) :
    chartPartial (fun y=>((g y)⁻¹) i j) x 0=
      -((g x)⁻¹*gncActualMetricTimeVariation g x*(g x)⁻¹) i j := by
  have U : IsUnit (g x).det := isUnit_iff_ne_zero.mpr kind.ne
  have QA (i j:Ix4) : DifferentiableAt ℝ (fun y=>((g y)⁻¹) i j) x :=
    (converse_actual_full_matrix_inverse_smooth g x G U i j).differentiableAt (by simp)
  have GA (i j:Ix4) : DifferentiableAt ℝ (fun y=>g y i j) x := (G i j).differentiableAt (by simp)
  have Z : ∀ᶠ y in 𝓝 x,(g y).det<0 :=
    (converse_actual_full_matrix_det_smooth g x G).continuousAt (Iio_mem_nhds kind)
  have N : ∀ᶠ y in 𝓝 x,IsUnit (g y).det := Z.mono fun _ hz=>isUnit_iff_ne_zero.mpr (ne_of_lt hz)
  exact congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (actual_matrixChartPartial_inv g x 0 GA QA N)

theorem gnc_actual_original_connection_time_variation_exact
    (g:Cov2) (x:SpaceTimeModel) (kind:(g x).det<0)
    (G:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (a i j:Ix4) :
    let Q := (g x)⁻¹
    let P := gncActualMetricTimeVariation g
    2*gncOriginalConnectionDot g x a i j=
      ∑ b:Ix4,(-(Q*P x*Q) a b*gncActualConnectionLowerTerm g x b i j+
        Q a b*gncActualConnectionLowerTerm P x b i j) := by
  let Q := fun z=>(g z)⁻¹
  let P := gncActualMetricTimeVariation g
  let B := fun (b:Ix4) (z:SpaceTimeModel)=>gncActualConnectionLowerTerm g z b i j
  let V := fun (b:Ix4) (z:SpaceTimeModel)=>Q z a b*B b z
  let W := fun z=>∑ b:Ix4,V b z
  have G2 (i j:Ix4) : ContDiffAt ℝ 2 (fun y=>g y i j) x := (G i j).of_le (by simp)
  have Dm (i j k:Ix4) : DifferentiableAt ℝ (fun y=>chartPartial (fun z=>g z i j) y k) x := by
    have T : DifferentiableAt ℝ (fderiv ℝ (fun y=>g y i j)) x :=
      ((G2 i j).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (eAxis k)).differentiableAt.comp x T
  have Db (b:Ix4) : DifferentiableAt ℝ (B b) x :=
    ((Dm b j i).add (Dm b i j)).sub (Dm i j b)
  have Dq (b:Ix4) : DifferentiableAt ℝ (fun z=>Q z a b) x :=
    (converse_actual_full_matrix_inverse_smooth g x G (isUnit_iff_ne_zero.mpr kind.ne) a b).differentiableAt (by simp)
  have Dv (b:Ix4) : DifferentiableAt ℝ (V b) x := (Dq b).mul (Db b)
  have Dw : DifferentiableAt ℝ W x := by
    change DifferentiableAt ℝ (∑ b:Ix4,V b) x
    exact DifferentiableAt.sum fun b _=>Dv b
  have Pdiff (k l m:Ix4) : chartPartial (fun z=>chartPartial (fun u=>g u k l) z m) x 0=
      chartPartial (fun z=>P z k l) x m :=
    actual_scalarChartPartial_second_symm _ x (G2 k l) 0 m
  have Bdiff (b:Ix4) : chartPartial (B b) x 0=gncActualConnectionLowerTerm P x b i j := by
    let U := fun z=>chartPartial (fun y=>g y b j) z i
    let T := fun z=>chartPartial (fun y=>g y b i) z j
    let R := fun z=>chartPartial (fun y=>g y i j) z b
    have Y : chartPartial (fun z=>U z+T z-R z) x 0=
        chartPartial (fun z=>U z+T z) x 0-chartPartial R x 0 := by
      change fderiv ℝ (U+T-R) x (eAxis 0)=_
      rw [(((Dm b j i).add (Dm b i j)).hasFDerivAt.sub (Dm i j b).hasFDerivAt).fderiv]
      rfl
    change chartPartial (fun z=>U z+T z-R z) x 0=_
    rw [Y,actual_written_partial_add U T x 0 (Dm b j i) (Dm b i j)]
    change chartPartial (fun z=>chartPartial (fun u=>g u b j) z i) x 0+
      chartPartial (fun z=>chartPartial (fun u=>g u b i) z j) x 0-
        chartPartial (fun z=>chartPartial (fun u=>g u i j) z b) x 0=_
    rw [Pdiff,Pdiff,Pdiff]
    rfl
  have Wdiff : chartPartial W x 0=
      ∑ b:Ix4,(-((Q x)*P x*(Q x)) a b*B b x+Q x a b*gncActualConnectionLowerTerm P x b i j) := by
    unfold W
    rw [actual_partial_fun_sum V x 0 Dv]
    apply Finset.sum_congr rfl
    intro b _
    change chartPartial (fun z=>Q z a b*B b z) x 0=_
    rw [actual_written_partial_mul _ _ _ _ (Dq b) (Db b),Bdiff,
      gnc_actual_original_inverse_time_variation_exact g x kind G a b]
  change 2*chartPartial (fun z=>W z/2) x 0=_
  have E : (fun z=>W z/2)=(fun z=>(1/2)*W z) := by funext z;ring
  rw [E,kn_scaling_actual_chart_partial W x (1/2) 0 Dw,Wdiff]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_inverse_time_variation_exact
#print axioms EMClassification.WedgeEdge.gnc_actual_original_connection_time_variation_exact
