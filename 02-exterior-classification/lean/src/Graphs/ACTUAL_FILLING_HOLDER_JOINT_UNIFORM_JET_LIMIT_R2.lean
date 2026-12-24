import TOD4_GRAPH_ACTUAL_SAME_HOLDER_JET_ASCOLI_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CLOSED_LOCAL_JET_R9
import integration_tod3.SpinActualFiniteChartCompactness

/-! One graph subsequence for the actual finite family of
chart/jet slots. Exact FTC relations pass in the genuine
uniform norm, and the original Hölder constant survives even
though stronger Hölder-norm convergence is not needed. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace MeasureTheory ContinuousLinearMap
open EMClassification.Tod3.SpinCompactness
open scoped Topology BoundedContinuousFunction ContDiff
noncomputable section

theorem actualFilling_same_finite_Holder_jet_subsequence
    {I : Type*} [Finite I] {X : I→Type*} [∀ i,MetricSpace (X i)] [∀ i,CompactSpace (X i)]
    (f : ℕ→∀ i,X i→ᵇℝ) (α : ℝ) (α₀ : 0<α) (C : I→ℝ)
    (C₀ : ∀ i,0≤C i)
    (b : ∀ n i x,|f n i x|≤C i)
    (H : ∀ n i x y,|f n i x-f n i y|≤C i*dist x y^α) :
    ∃ r : ℕ→ℕ,∃ g : ∀ i,X i→ᵇℝ,
      StrictMono r ∧ (∀ i,Tendsto (fun n=>f (r n) i) atTop (𝓝 (g i))) ∧
       (∀ i x,|g i x|≤C i) ∧ ∀ i x y,|g i x-g i y|≤C i*dist x y^α := by
  have loc (i : I) (r : ℕ→ℕ) (_ : StrictMono r) :
      ∃ (s : ℕ→ℕ) (z : X i→ᵇℝ),StrictMono s ∧
        Tendsto (fun n=>f (r (s n)) i) atTop (𝓝 z) := by
    obtain ⟨z,s,hs,hz,_,_⟩ := actualGraph_compact_same_Holder_jet_subsequence (fun n=>f (r n) i)
      α (C i) α₀ (C₀ i) (fun n=>b (r n) i) (fun n=>H (r n) i)
    exact ⟨s,z,hs,hz⟩
  obtain ⟨r,g,hr,hg⟩ := actual_finite_chartStrong_diagonal f loc
  have T (i : I) : Tendsto (fun n=>f (r n) i) atTop (𝓝 (g i)) := tendsto_pi_nhds.mp hg i
  have V (i : I) (x : X i) : Tendsto (fun n=>f (r n) i x) atTop (𝓝 (g i x)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto (g i)).comp (T i)
  refine ⟨r,g,hr,T,?_,?_⟩
  · intro i x
    exact le_of_tendsto (V i x).abs (Eventually.of_forall (fun n=>b (r n) i x))
  · intro i x y
    exact le_of_tendsto ((V i x).sub (V i y)).abs (Eventually.of_forall (fun n=>H (r n) i x y))

def actualFillingUniformFTCFunction {X : Type*} [MetricSpace X]
    (γ : ℝ→X) (γC : Continuous γ) (a b : ℝ) : (X→ᵇℝ)→L[ℝ]ℝ := by
  let J : (X→ᵇℝ)→ₗ[ℝ]ℝ :=
    { toFun := fun u=>∫ t in a..b,u (γ t)
      map_add' := fun u v=>by
        change (∫ t in a..b,(u (γ t)+v (γ t)))=_
        exact intervalIntegral.integral_add ((u.continuous.comp γC).intervalIntegrable a b)
          ((v.continuous.comp γC).intervalIntegrable a b)
      map_smul' := fun r u=>by
        change (∫ t in a..b,r*u (γ t))=r*(∫ t in a..b,u (γ t))
        exact intervalIntegral.integral_const_mul r _ }
  apply J.mkContinuous |b-a|
  intro u
  change ‖(∫ t in a..b,u (γ t))‖ ≤ |b-a| * ‖u‖
  have F (t : ℝ) (_ : t∈uIoc a b) : ‖u (γ t)‖≤‖u‖ := u.norm_coe_le_norm _
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const F

theorem actualFilling_uniform_chart_jet_limit_keeps_exact_axis_FTC
    {S : Set SpaceModel} (T : ActualFillingHolderAxisSegment S)
    (u v : ℕ→S→ᵇℝ) (q g : S→ᵇℝ)
    (U : Tendsto u atTop (𝓝 q)) (G : Tendsto v atTop (𝓝 g))
    (FTC : ∀ n,u n (T.path T.right)-u n (T.path T.left)=
      ∫ t in T.left..T.right,v n (T.path t)) :
    q (T.path T.right)-q (T.path T.left)=∫ t in T.left..T.right,g (T.path t) := by
  let R := actualFillingUniformFTCFunction T.path T.pathContinuous T.left T.right
  have E : Tendsto (fun n=>R (v n)) atTop (𝓝 (R g)) := (R.continuous.tendsto g).comp G
  have B (s : S) : Tendsto (fun n=>u n s) atTop (𝓝 (q s)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const s).continuous.tendsto q).comp U
  have Rn (n : ℕ) : u n (T.path T.right)-u n (T.path T.left)=R (v n) := FTC n
  have L := (B (T.path T.right)).sub (B (T.path T.left))
  change q (T.path T.right)-q (T.path T.left)=R g
  apply tendsto_nhds_unique L
  simpa only [Rn] using E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_finite_Holder_jet_subsequence
#print axioms EMClassification.Tod4.actualFilling_uniform_chart_jet_limit_keeps_exact_axis_FTC