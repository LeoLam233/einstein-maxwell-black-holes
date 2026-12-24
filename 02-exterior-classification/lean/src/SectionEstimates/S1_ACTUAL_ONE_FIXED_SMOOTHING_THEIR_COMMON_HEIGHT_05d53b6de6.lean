import TOD4_TOD5_S1_ACTUAL_THE_TRUE_FINITE_MANIFOLD_PARTITION_KEEPS_MASS_AND_ACTIVE_CLOSED_SUPPORT_IN_EACH_RECEIVING_CHART
import TOD4_TOD5_S1_ACTUAL_THE_COMPACT_TRUE_WRITTEN_PARTITION_WEIGHTS_PAY_ONE_UNIFORM_DERIVATIVE_PRICE_FOR_SMOOTHING_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff BigOperators
noncomputable section

/-- These numbers are fixed before choosing any convolution
scale. They price each true receiving metric and the native
partition derivative, not the approximation being constructed. -/
structure ActualS1NativeBlendPrice where
  tube : ℝ
  margin : ℝ
  orientation : ℝ
  shift : ℝ
  weights : ℝ
  metric : NNReal
  tube_pos : 0<tube
  margin_pos : 0<margin
  orientation_pos : 0<orientation
  shift_nonneg : 0≤shift
  weights_nonneg : 0≤weights

def ActualS1NativeBlendPrice.nativeUpper (B : ActualS1NativeBlendPrice) : ℝ :=
  min B.tube (min B.orientation (min (1/2:ℝ) (B.margin/8))) /
    (2*(1+(B.metric:ℝ)+B.shift+B.weights))

theorem ActualS1NativeBlendPrice.nativeUpper_pos (B : ActualS1NativeBlendPrice) :
    0<B.nativeUpper := by
  have h := B.tube_pos
  have j := B.margin_pos
  have k := B.orientation_pos
  have s := B.shift_nonneg
  have p := B.weights_nonneg
  unfold ActualS1NativeBlendPrice.nativeUpper
  positivity

theorem ActualS1NativeBlendPrice.nativeUpper_controls_every_final_smoothing_error
    (B : ActualS1NativeBlendPrice) (d : ℝ) (d₀ : 0≤d) (dB : d≤B.nativeUpper) :
    d≤B.tube ∧ (B.metric:ℝ)*(2*d)≤B.orientation ∧ B.shift*(2*d)≤1/2∧
    B.shift*(2*d)≤B.margin/4 ∧ d*B.weights≤B.margin/8 := by
  let r := min B.tube (min B.orientation (min (1/2:ℝ) (B.margin/8)))
  let c := 2*(1+(B.metric:ℝ)+B.shift+B.weights)
  have A := B.shift_nonneg
  have W := B.weights_nonneg
  have M := B.metric.property
  have c₀ : 0<c := by dsimp [c]; positivity
  have P : d*c≤r := (le_div_iff₀ c₀).mp dB
  have control (x : ℝ) (X : x≤c) : d*x≤r :=
    (mul_le_mul_of_nonneg_left X d₀).trans P
  have h₁ : 1≤c := by dsimp [c]; linarith only [A,W,M]
  have h₂ : 2*(B.metric:ℝ)≤c := by dsimp [c]; linarith only [A,W]
  have h₃ : 2*B.shift≤c := by dsimp [c]; linarith only [M,W]
  have h₄ : B.weights≤c := by dsimp [c]; linarith only [A,W,M]
  have m_t : r≤B.tube := min_le_left _ _
  have m_η : r≤B.orientation := (min_le_right _ _).trans (min_le_left _ _)
  have m_s : r≤1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m_b : r≤B.margin/8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m_b' : B.margin/8≤B.margin/4 := by linarith only [B.margin_pos]
  have dMetric : (B.metric:ℝ)*(2*d)=d*(2*(B.metric:ℝ)) := by ring
  have dShift : B.shift*(2*d)=d*(2*B.shift) := by ring
  refine ⟨?_,?_,?_,?_,(control _ h₄).trans m_b⟩
  · simpa only [mul_one] using (control _ h₁).trans m_t
  · rw [dMetric]; exact (control _ h₂).trans m_η
  · rw [dShift]; exact (control _ h₃).trans m_s
  · rw [dShift]; exact (control _ h₃).trans (m_b.trans m_b')

/-- A single positive accuracy can satisfy the native
finite list of receivers as well as the physical annulus and
both artificial rim requirements. -/
theorem actualS1_one_positive_smoothing_accuracy_respects_every_real_finite_receiving_room
    {I : Type*} (S : Finset I) (B : I→ActualS1NativeBlendPrice)
    (a : ℝ) (a₀ : 0<a) :
    ∃ d>0,d≤a∧∀ i∈S,d≤(B i).nativeUpper := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨a,a₀,le_rfl,by simp⟩
  | @insert i S n ih =>
    obtain ⟨d,d₀,dA,E⟩ := ih
    refine ⟨min d (B i).nativeUpper,lt_min d₀ (B i).nativeUpper_pos,
      (min_le_left _ _).trans dA,?_⟩
    intro j J
    rcases Finset.mem_insert.mp J with rfl|J
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (E j J)

set_option maxHeartbeats 5200000 in
/-- In a real receiving chart, the final globally blended
scalar has the actual unit cone margin and stays in the same
physical height tube. The contribution of an active support
is evaluated in that very receiving chart at its own event;
only inactive terms are discarded. -/
theorem actualS1_one_true_manifold_partition_writes_the_final_strict_physical_blend_in_each_receiving_chart
    {Y I : Type*} [TopologicalSpace Y]
    (S : Finset I) (χ u : I→Y→ℝ) (f : Y→ℝ)
    (e : OpenPartialHomeomorph Y SpaceModel) (N : Set Y) (NO : IsOpen N)
    (K : Set SpaceModel) (KT : K⊆e.target) (KN : Set.MapsTo e.symm K N)
    (p : ActualS1NativeBlendPrice) (δ : ℝ) (δ₀ : 0≤δ) (δp : δ≤p.nativeUpper)
    (mass : ∀ y∈N,∑ i∈S,χ i y=1) (positive : ∀ y∈N,∀ i∈S,0≤χ i y)
    (pD : ∀ x∈K,∀ i∈S,DifferentiableAt ℝ (χ i∘e.symm) x)
    (uD : ∀ x∈K,∀ i∈S,e.symm x∈tsupport (χ i)→DifferentiableAt ℝ (u i∘e.symm) x)
    (err : ∀ x∈K,∀ i∈S,e.symm x∈tsupport (χ i)→|u i (e.symm x)-f (e.symm x)|≤δ)
    (PBound : ∀ x∈K,∀ v : SpaceModel,(∑ i∈S,|fderiv ℝ (χ i∘e.symm) x v|)≤p.weights*‖v‖)
    (O : Set (ℝ×SpaceModel))
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (gL : LipschitzOnWith p.metric g O)
    (buffer : ∀ x∈K,∀ t,|t-f (e.symm x)|≤p.tube→(t,x)∈O)
    (pay : (p.metric:ℝ)≤2*p.shift*p.orientation)
    (vert : ∀ z∈O,g z (1,0) (1,0)≤0∧∀ v,g z (1,0) v=g z v (1,0))
    (cross : ∀ z∈O,∀ v : ℝ×SpaceModel,‖v‖=1→g z v v≤0→g z v (1,0)≤0→g z v (1,0)≤ -2*p.orientation)
    (native : ∀ x∈K,∀ i∈S,e.symm x∈tsupport (χ i)→
      ∀ v : ℝ×SpaceModel,
      g (u i (e.symm x),x) v v≤0→g (u i (e.symm x),x) v (1,0)<0→
        p.margin*‖v‖≤v.1-fderiv ℝ (u i∘e.symm) x v.2) :
    let H := fun y=>∑ i∈S,χ i y*u i y
    let w := H∘e.symm
    ∀ x∈K,|w x-f (e.symm x)|≤δ∧(w x,x)∈O∧
      ∀ v : ℝ×SpaceModel,‖v‖=1→g (w x,x) v v≤0→g (w x,x) v (1,0)≤0→
        p.margin/8≤v.1-fderiv ℝ w x v.2 := by
  intro H w x X
  let φ := fun i=>χ i∘e.symm
  let ψ := fun i=>u i∘e.symm
  have E : (fun y=>∑ i∈S,φ i y*ψ i y)=w := rfl
  have s (i : I) (A : x∈tsupport (φ i)) : e.symm x∈tsupport (χ i) :=
    actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target e (χ i) x (KT X) A
  have M := actualS1_the_same_native_chart_reads_the_real_partition_mass_germ_and_each_active_support
    e χ S N NO mass positive (fun _=>univ) (fun _ _=>subset_univ _) x (KT X) (KN X)
  obtain ⟨tube,loss,small,slope,weights⟩ := p.nativeUpper_controls_every_final_smoothing_error δ δ₀ δp
  rw [←E]
  exact actualS1_finite_smoothing_uses_its_own_blended_original_metric_and_keeps_one_strict_margin
    S φ ψ x (f (e.symm x)) δ p.margin p.orientation p.shift p.weights δ₀ p.weights_nonneg
    p.margin_pos p.orientation_pos p.shift_nonneg M.1 M.2.1
    (fun i I _=>pD x X i I) (fun i I A=>uD x X i I (s i A))
    (fun i I A=>err x X i I (s i A)) (PBound x X) weights O g gL
    (fun t T=>buffer x X t (T.trans tube)) pay loss small slope
    (fun z Z=>(vert z Z).1) (fun z Z=>(vert z Z).2) cross (fun i I A=>native x X i I (s i A))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1NativeBlendPrice.nativeUpper_pos
#print axioms EMClassification.Tod4.ActualS1NativeBlendPrice.nativeUpper_controls_every_final_smoothing_error
#print axioms EMClassification.Tod4.actualS1_one_positive_smoothing_accuracy_respects_every_real_finite_receiving_room
#print axioms EMClassification.Tod4.actualS1_one_true_manifold_partition_writes_the_final_strict_physical_blend_in_each_receiving_chart
