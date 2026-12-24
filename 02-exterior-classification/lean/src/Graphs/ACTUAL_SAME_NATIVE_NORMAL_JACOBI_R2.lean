import TOD4_GRAPH_ACTUAL_TILTED_NORMAL_POINT_JACOBI_PRODUCER_R3
import TOD4_GRAPH_ACTUAL_TRUE_NATIVE_H_K_RECHART

/-! Same actual normal chart, with the physical immersion's
own h, K and frame. There is no extra connection, Weingarten
or Codazzi field, and no positive Killing lapse assumption. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_shape_square_in_native_normal_chart
    (h K : SpatialCov2) (x : SpaceModel)
    (I : h x=1) (S : ∀ i k,K x i k=K x k i) :
    actualGraphShapeSquare h K x=∑ i : Ix3,∑ k : Ix3,(K x i k)^2 := by
  simp only [actualGraphShapeSquare,I,inv_one,Matrix.one_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun k _=>congrArg (fun t : ℝ=>K x i k*t) (S k i))

set_option maxHeartbeats 2500000 in
theorem actualGraph_true_native_normal_chart_Jacobi
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceModel) (o : IsOpen O) (x : SpaceModel) (X : x∈O)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (M : ∀ y∈O,MetricConnectionAt G (j y))
    (Q : ∀ y∈O,MetricJetAt G (j y))
    (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (ng : ∀ y∈O,∀ v,(∀ w,chartB G (j y) w v=0)→v=0)
    (jC : ContDiffOn ℝ ∞ j O) (nC : ContDiffOn ℝ ∞ n O)
    (TD : ∀ y∈O,DifferentiableAt ℝ T (j y))
    (TS : ContDiffAt ℝ (1+1) T (j x)) (TK : normKillingNear G T (j x))
    (ortho : ∀ y∈O,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)
    (unit : ∀ y∈O,chartB G (j y) (n y) (n y)= -1)
    (hC : ∀ i k,ContDiffOn ℝ ∞ (fun y=>actualGraphImmersionNativeH G j y i k) O)
    (hdet : ∀ y∈O,(actualGraphImmersionNativeH G j y).det≠0)
    (hI : actualGraphImmersionNativeH G j x=1)
    (h₀ : ∀ i k a,fderiv ℝ (fun y=>actualGraphImmersionNativeH G j y i k) x a=0)
    (LD : ∀ a b,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma (actualGraphImmersionNativeH G j) y a b) x)
    (KD : ∀ a b,DifferentiableAt ℝ (fun y=>actualGraphImmersionNativeKField G j n y a b) x)
    (maximal : (fun y=>∑ i : Ix3,∑ k : Ix3,
      ((actualGraphImmersionNativeH G j y)⁻¹) i k*actualGraphImmersionNativeK G j n y i k)=ᶠ[𝓝 x] fun _=>0)
    (D : ∀ i : Ix3,DifferentiableAt ℝ (fun y=>fderiv ℝ (graphWrittenPair G j n (T∘j)) y (endUnitAxis i)) x) :
    actualHorizontalIntrinsicLaplacian (actualGraphImmersionNativeH G j)
      (fun y=>-graphWrittenPair G j n (T∘j) y) x=
      (-chartB G (j x) (n x) (T (j x)))*actualGraphRestrictedKillingPotential G j n x := by
  let h := actualGraphImmersionNativeH G j
  let K : SpaceModel→SpaceModel→SpaceModel→ℝ := fun y a b=>actualGraphImmersionNativeKField G j n y a b
  let L := normCutIntrinsicGamma h
  let e : Ix4→SpaceTimeModel := Fin.cases (n x) (fun i=>fderiv ℝ j x (endUnitAxis i))
  have JC (y : SpaceModel) (Y : y∈O) : ContDiffAt ℝ ∞ j y := jC.contDiffAt (o.mem_nhds Y)
  have NC (y : SpaceModel) (Y : y∈O) : ContDiffAt ℝ ∞ n y := nC.contDiffAt (o.mem_nhds Y)
  have shape (y : SpaceModel) (Y : y∈O) (a b : SpaceModel) :=
    actualGraph_immersion_actual_split_and_Weingarten G j n y a b (Q y Y) (M y Y)
      ((JC y Y).of_le (by simp)) ((NC y Y).differentiableAt (by simp))
      ((o.eventually_mem Y).mono unit) ((o.eventually_mem Y).mono ortho) (ng y Y) (isUnit_iff_ne_zero.mpr (hdet y Y))
  have nearD : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y)∧DifferentiableAt ℝ j y∧
      DifferentiableAt ℝ n y∧DifferentiableAt ℝ T (j y) := (o.eventually_mem X).mono
    (fun y Y=>⟨M y Y,(JC y Y).differentiableAt (by simp),(NC y Y).differentiableAt (by simp),TD y Y⟩)
  have split : ∀ᶠ y in 𝓝 x,∀ a b,immersionSecond G j y a b=fderiv ℝ j y (L y a b)+K y a b • n y :=
    (o.eventually_mem X).mono (fun y Y a b=>(shape y Y a b).1)
  have sy (i k : Ix3) : (fun y=>K y (endUnitAxis i) (endUnitAxis k))=ᶠ[𝓝 x]
      (fun y=>K y (endUnitAxis k) (endUnitAxis i)) :=
    (o.eventually_mem X).mono (fun y Y=>actualGraph_immersion_same_shape_symmetry G j n y
      (endUnitAxis i) (endUnitAxis k) (M y Y) ((JC y Y).of_le (by simp)))
  have wei (i : Ix3) : (fun y=>normCutPullNabla G j n y (endUnitAxis i))=ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,(∑ k : Ix3,((h y)⁻¹) l k*K y (endUnitAxis i) (endUnitAxis k)) •
        fderiv ℝ j y (endUnitAxis l)) := (o.eventually_mem X).mono
    (fun y Y=>actualGraph_same_Weingarten_sum_axes G j n y i (shape y Y (endUnitAxis i) 0).2)
  have frame := actualGraph_same_normalized_immersion_makes_Lorentz_frame G j n x (unit x X) (ortho x X) (M x X).symm hI
  have Jac := actualGraph_same_normal_chart_Jacobi_from_maximal_trace_and_Codazzi hDim G j n T h O o x X
    hI hC hdet h₀ L K (M x X) near TS TK ((JC x X).of_le (by simp)) ((NC x X).of_le (by simp))
    nearD LD KD split ((o.eventually_mem X).mono ortho) ((o.eventually_mem X).mono unit)
    (actualGraph_same_normalized_induced_connection_vanishes h x h₀) sy maximal wei
    e rfl (fun _=>rfl) frame D
  rw [actualGraph_normal_Ricci_value_independent_of_spatial_frame G j n x e rfl] at Jac
  unfold actualGraphRestrictedKillingPotential
  rw [actualGraph_same_shape_square_in_native_normal_chart _ _ x hI (fun i k=>(sy i k).self_of_nhds)]
  exact Jac

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_shape_square_in_native_normal_chart
#print axioms EMClassification.Tod4.actualGraph_true_native_normal_chart_Jacobi