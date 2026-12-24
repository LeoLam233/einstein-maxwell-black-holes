import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_EXACT_INTRINSIC_JACOBI
import TOD4_GRAPH_ACTUAL_ANGLE_CONTRACTED_CODAZZI_R2

/-! The actual normal-chart Killing lapse equation from the
same differentiated maximal trace and physical Codazzi. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 3200000 in
theorem actualGraph_same_normal_chart_Jacobi_from_maximal_trace_and_Codazzi
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (h : SpatialCov2) (O : Set SpaceModel) (o : IsOpen O) (x : SpaceModel) (X : x∈O)
    (hI : h x=1) (hC : ∀ i k,ContDiffOn ℝ ∞ (fun y=>h y i k) O)
    (hdet : ∀ y∈O,(h y).det≠0)
    (h0 : ∀ i k a,fderiv ℝ (fun y=>h y i k) x a=0)
    (L : SpaceModel→SpaceModel→SpaceModel→SpaceModel)
    (K : SpaceModel→SpaceModel→SpaceModel→ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (TS : ContDiffAt ℝ (1+1) T (j x)) (TK : normKillingNear G T (j x))
    (hj : ContDiffAt ℝ (2+1) j x) (hn : ContDiffAt ℝ (1+1) n x)
    (hNear : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ T (j y))
    (hL : ∀ a b,DifferentiableAt ℝ (fun y=>L y a b) x)
    (hK : ∀ a b,DifferentiableAt ℝ (fun y=>K y a b) x)
    (split : ∀ᶠ y in 𝓝 x,∀ a b,immersionSecond G j y a b=
      fderiv ℝ j y (L y a b)+K y a b • n y)
    (orth : ∀ᶠ y in 𝓝 x,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1)
    (L₀ : ∀ a b,L x a b=0)
    (sym : ∀ i k,(fun y=>K y (endUnitAxis i) (endUnitAxis k))=ᶠ[𝓝 x]
      fun y=>K y (endUnitAxis k) (endUnitAxis i))
    (maximal : (fun y=>∑ i : Ix3,∑ l : Ix3,
      ((h y)⁻¹) i l*K y (endUnitAxis i) (endUnitAxis l))=ᶠ[𝓝 x] fun _=>(0:ℝ))
    (weingarten : ∀ i : Ix3,
      (fun y=>normCutPullNabla G j n y (endUnitAxis i))=ᶠ[𝓝 x]
        fun y=>∑ l : Ix3,(∑ m : Ix3,((h y)⁻¹) l m*K y (endUnitAxis i) (endUnitAxis m)) •
          fderiv ℝ j y (endUnitAxis l))
    (e : Ix4→SpaceTimeModel) (eN : e 0=n x)
    (eJ : ∀ i : Ix3,e i.succ=fderiv ℝ j x (endUnitAxis i))
    (frame : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b)
    (D : ∀ i : Ix3,DifferentiableAt ℝ
      (fun y=>fderiv ℝ (graphWrittenPair G j n (T∘j)) y (endUnitAxis i)) x) :
    actualHorizontalIntrinsicLaplacian h (fun y=>-graphWrittenPair G j n (T∘j) y) x =
      (-chartB G (j x) (n x) (T (j x)))*
        ((∑ i : Ix3,∑ l : Ix3,(K x (endUnitAxis i) (endUnitAxis l))^2)+
           normActualHamiltonianRicci G (j x) e 0 0) := by
  let z := endUnitAxis
  let I : SpaceModel→Matrix Ix3 Ix3 ℝ := fun y=>(h y)⁻¹
  let B : SpaceModel→Matrix Ix3 Ix3 ℝ := fun y i l=>K y (z i) (z l)
  let k : Ix3→Ix3→SpaceModel→ℝ := fun i l y=>∑ m : Ix3,I y l m*B y i m
  obtain ⟨NI,DI,ZI,_⟩ := actualGraph_normal_chart_produces_true_inverse_and_connection_traces h O o x X hI hC hdet h0
  have kx (i l : Ix3) : k i l x=B x i l := by
    change (∑ m : Ix3,actualHorizontalInverseMetric h x l m*B x i m)=_
    rw [NI,Finset.sum_eq_single l]
    · simp
    · intro m _ M'
      rw [Matrix.one_apply_ne M'.symm,zero_mul]
    · simp
  have hk (i l : Ix3) : DifferentiableAt ℝ (k i l) x :=
    DifferentiableAt.fun_sum (fun m _=>(DI l m).mul (hK (z i) (z m)))
  have kd (i l : Ix3) : fderiv ℝ (k i l) x (z i)=fderiv ℝ (fun y=>B y i l) x (z i) :=
    actualGraph_normal_chart_same_inverse_row_derivative I (fun y m=>B y i m) x (z i) l NI
      (fun m=>DI l m) (fun m=>ZI l m _) (fun m=>hK (z i) (z m))
  have hT (l : Ix3) : ∑ i : Ix3,fderiv ℝ (fun y=>B y i i) x (z l)=0 :=
    actualGraph_normal_chart_maximal_trace_derivative_zero I B x (z l) NI DI
      (fun i m=>ZI i m _) (fun i m=>hK (z i) (z m)) maximal
  have Cod (l : Ix3) : (∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ := by
    simp_rw [kd]
    exact actualGraph_angle_contracted_codazzi G j n L K x z l M near hj
      (hn.differentiableAt (by norm_num)) hL hK split orth unit (fun i m=>L₀ _ _) sym (hT l) e eN eJ frame
  have split₀ (i l : Ix3) : immersionSecond G j x (z i) (z l)=k i l x • n x := by
    rw [split.self_of_nhds,L₀,map_zero,zero_add,kx]
  have sym₀ (i l : Ix3) : k i l x=k l i x := by
    rw [kx,kx]
    exact (sym i l).self_of_nhds
  have Jac := actualGraph_Killing_lapse_Jacobi_without_transverse_assumption hDim G T j n x z k
    M near TS TK (hj.of_le (by norm_num)) hn hNear hk weingarten split₀ sym₀ e eN eJ frame Cod
  dsimp only at Jac
  simp_rw [kx] at Jac
  exact actualGraph_true_restricted_Killing_pair_trace_reads_same_intrinsic_laplacian
    G j n (T∘j) h O o x X hI hC hdet h0 _ D Jac

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_normal_chart_Jacobi_from_maximal_trace_and_Codazzi
