import TOD4_DEGENERATE_END_ACTUAL_NH_TIME_RADIAL_CONNECTION_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_HORIZON_DERIVATIVE_ROWS

/-! Trace identities of the real Christoffels on the entire
near-horizon chart, before taking a derivative or restricting
to its null sheet. The time trace vanishes as a germ. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_same_connection_trace_is_contracted_metric_first_jet
    (g : Cov2) (x : SpaceTimeModel) (i : Ix4)
    (sym : ∀ a b,((g x)⁻¹) a b=((g x)⁻¹) b a)
    (S : ∀ y a b,g y a b=g y b a) :
    (∑ k : Ix4,christoffel g x k i k)=
      (∑ k : Ix4,∑ l : Ix4,((g x)⁻¹) k l*chartPartial (fun z=>g z l k) x i)/2 := by
  let Q := (g x)⁻¹
  let A := fun k l=>Q k l*chartPartial (fun z=>g z l k) x i
  let B := fun k l=>Q k l*chartPartial (fun z=>g z l i) x k
  let C := fun k l=>Q k l*chartPartial (fun z=>g z i k) x l
  have e (k : Ix4) : christoffel g x k i k=((∑ l : Ix4,A k l)+
      (∑ l : Ix4,B k l)-(∑ l : Ix4,C k l))/2 := by
    change (∑ l : Ix4,Q k l*(chartPartial (fun z=>g z l k) x i+
      chartPartial (fun z=>g z l i) x k-chartPartial (fun z=>g z i k) x l))/2=_
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,A,B,C]
  have eq : (∑ k : Ix4,∑ l : Ix4,B k l)=(∑ k : Ix4,∑ l : Ix4,C k l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold B C
    rw [show Q l k=Q k l from sym l k,show (fun z=>g z k i)=(fun z=>g z i k) from funext (fun z=>S z k i)]
  change (∑ k : Ix4,christoffel g x k i k)=(∑ k : Ix4,∑ l : Ix4,A k l)/2
  simp_rw [e,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [eq,add_sub_cancel_right]

theorem actualNH_same_stationary_time_trace_r_derivative_zero
    (g : Cov2) (x : SpaceTimeModel)
    (sym : ∀ᶠ y in 𝓝 x,∀ a b,((g y)⁻¹) a b=((g y)⁻¹) b a)
    (S : ∀ y a b,g y a b=g y b a)
    (T : ∀ᶠ y in 𝓝 x,∀ a b,chartPartial (fun z=>g z a b) y 0=0)
    (D : ∀ k : Ix4,DifferentiableAt ℝ (fun y=>christoffel g y k 0 k) x) :
    (∑ k : Ix4,chartPartial (fun y=>christoffel g y k 0 k) x 1)=0 := by
  have trace : (fun y=>∑ k : Ix4,christoffel g y k 0 k)=ᶠ[𝓝 x](fun _=>0) := by
    filter_upwards [sym,T] with y Y Z
    rw [actualNH_same_connection_trace_is_contracted_metric_first_jet g y 0 Y S]
    simp only [Z,mul_zero,Finset.sum_const_zero,zero_div]
  have E := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis 1)) trace.fderiv_eq
  change fderiv ℝ (fun y=>∑ k : Ix4,christoffel g y k 0 k) x (eAxis 1)=
    fderiv ℝ (fun _ : SpaceTimeModel=>(0:ℝ)) x (eAxis 1) at E
  rw [(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply] at E
  simpa only [fderiv_fun_sum (fun k _=>D k),_root_.sum_apply,chartPartial] using E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_connection_trace_is_contracted_metric_first_jet
#print axioms EMClassification.Tod4.actualNH_same_stationary_time_trace_r_derivative_zero