import integration_tod3.SpinActualParallelSpinChart
import integration_tod3.SpinActualWeakChartCutoffs

/-! Produce the precise parallel-chart witness from an actual
local limit. A cutoff extends only the *written coefficients*
needed by one elementary ODE proof; the original field and
the original covariant equation are unchanged on a convex box. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory SpinWeak SpinCompactness TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_parallel_spin_witness_from_true_local_continuous_chart
    {X : Type*} [TopologicalSpace X] (x : X) (G : Set X) (Go : IsOpen G) (xG : x∈G)
    (r : X→CubePoint) (rc : ContinuousOn r G) (O : Opens CubePoint) (rO : MapsTo r G O)
    (u : X→ℝ) (q : CubePoint→Spin) (same : ∀ y∈G,u y=sqSpin (q (r y)))
    (Z : CubePoint→Fin 2→CubePoint→L[ℝ] ℂ)
    (qs : ∀ y∈O,∀ j,HasFDerivAt (fun p=>q p j) (Z y j) y)
    (E : CubePoint→Tangent) (V Γ : CubePoint→CubePoint→Tangent)
    (Es : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) O)
    (Vs : ∀ w i,ContDiffOn ℝ ∞ (fun y=>V y w i) O)
    (eq : ∀ y∈O,∀ w,(fun j=>Z y j w)=
      -writtenSpinConnection (Γ y w) (q y)-(1/2:ℂ) • clV (E y) (clV (V y w) (q y))) :
    Nonempty (ActualParallelSpinChart u x) := by
  obtain ⟨C⟩ := actual_spin_chart_cutoffs O (r x) (rO xG)
  obtain ⟨δ,δ₀,S⟩ := Metric.isOpen_iff.mp C.W.isOpen (r x) C.here
  let B := Metric.ball (r x) δ
  let U := G∩r ⁻¹' B
  let E' := fun y=>C.η y • E y
  let V' := fun y w=>C.η y • V y w
  have Bo : IsOpen B := Metric.isOpen_ball
  have Uo : IsOpen U := rc.isOpen_inter_preimage Go Bo
  have xo : x∈U := ⟨xG,Metric.mem_ball_self δ₀⟩
  refine ⟨{
    W := U
    openW := Uo
    xW := xo
    r := r
    box := B
    convexBox := convex_ball (r x) δ
    into := fun _ hy=>hy.2
    q := q
    Z := Z
    E := E'
    V := V'
    γ := Γ
    same := fun y hy=>same y hy.1
    smooth := fun y hy=>qs y (C.VΩ (C.WV (S hy)))
    hEc := fun i=>(smooth_local_coefficient_cutoff C.ηtest (Es i)).continuous
    hVc := fun w i=>(smooth_local_coefficient_cutoff C.ηtest (Vs w i)).continuous
    parallel := ?_ }⟩
  intro y hy w
  have χ : C.η y=1 := C.ηone y (C.WV (S hy))
  change _=-writtenSpinConnection (Γ y w) (q y)-
    (1/2:ℂ) • clV (C.η y • E y) (clV (C.η y • V y w) (q y))
  rw [χ,one_smul,one_smul]
  exact eq y (C.VΩ (C.WV (S hy))) w

#print axioms actual_parallel_spin_witness_from_true_local_continuous_chart
end
end EMClassification.Tod3.SpinClifford
