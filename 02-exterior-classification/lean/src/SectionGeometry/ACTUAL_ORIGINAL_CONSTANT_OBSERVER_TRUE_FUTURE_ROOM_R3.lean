import TOD4_S1_ACTUAL_CUTOFF_OF_ONE_TRUE_PHYSICAL_CONSTANT_OBSERVER_R2
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Start the smoothing of a merely continuous time orientation
using the actual original local native constant vector selected
at its center, not a stationary or independent orientation. -/
theorem ClassificationInput.actualS1_original_chart_constant_observer_is_future_near_center
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) :
    ∃ (P : Set M) (u : SpaceTimeModel),IsOpen P ∧ p∈P ∧ P⊆(extChartAt STModel p).source ∧
      ∀ y∈P,FutureTimelike H.g H.timeDirection y (chartBackward p y u) := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let w := writtenTime H.timeDirection p
  let z := e p
  let v := w z
  have Z : z∈e.target := e.map_source (mem_extChartAt_source p)
  have C := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction p (show e.target⊆(extChartAt STModel p).target from Subset.rfl)
  let a := fun x=>chartB G x v v
  let b := fun x=>chartB G x v (w x)
  have gS : ContinuousOn (chartB G) e.target := (actualChartB_smooth H.g H.g_smooth p).continuousOn
  have uS := gS.clm_apply (continuousOn_const (c:=v))
  have A : ContinuousOn a e.target := uS.clm_apply continuousOn_const
  have B : ContinuousOn b e.target := uS.clm_apply C.continuous
  let U := e.target∩a⁻¹'(Iio (0:ℝ))
  let W := U∩b⁻¹'(Iio (0:ℝ))
  have Uo : IsOpen U := A.isOpen_inter_preimage (isOpen_extChartAt_target p) isOpen_Iio
  have Wo : IsOpen W := (B.mono inter_subset_left).isOpen_inter_preimage Uo isOpen_Iio
  have ZW : z∈W := ⟨⟨Z,C.time z Z⟩,C.time z Z⟩
  let P := e.source∩e⁻¹'W
  have Po : IsOpen P := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Wo
  refine ⟨P,v,Po,⟨mem_extChartAt_source p,ZW⟩,inter_subset_left,fun x X=>?_⟩
  have AE : chartB G (e x) v v=H.g x (chartBackward p x v) (chartBackward p x v) :=
    chartB_read_at_source H.g p x X.1 v v
  have BE : chartB G (e x) v (w (e x))=H.g x (chartBackward p x v) (H.timeDirection x) :=
    chartB_read_time H.g H.timeDirection p x X.1 v
  exact ⟨AE ▸ X.2.1.2,BE ▸ X.2.2⟩

/-- Finite true future vectors can be combined with nonnegative
weights solely in the actual original tangent fiber. At least one
positive weight keeps the result strictly future timelike. -/
theorem ClassificationInput.actualS1_same_original_future_weighted_finite_sum
    (H : ClassificationInput (M:=M) (S:=S)) (x : M)
    {I : Type*} (J : Finset I) (w : I→ℝ) (v : I→TVec x)
    (W : ∀ i∈J,0≤w i)
    (V : ∀ i∈J,0<w i→FutureTimelike H.g H.timeDirection x (v i))
    (pos : ∃ i∈J,0<w i) :
    FutureTimelike H.g H.timeDirection x (∑ i∈J,w i • v i) := by
  classical
  let g := H.g x
  let o := H.timeDirection x
  obtain ⟨A,R⟩ := H.lorentz x
  have pair (i j : I) (I₀ : i∈J) (J₀ : j∈J) : g (w i • v i) (w j • v j)≤0 := by
    rcases (W i I₀).lt_or_eq with hi|hi
    · rcases (W j J₀).lt_or_eq with hj|hj
      · have P := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive g A R o (v i) (v j)
          (H.timelike_direction x) (V i I₀ hi).1.le (V i I₀ hi).2 (V j J₀ hj).1.le (V j J₀ hj).2
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hj.le (mul_nonpos_of_nonneg_of_nonpos hi.le P)
      · rw [←hj,zero_smul,map_zero]
    · rw [←hi,zero_smul,map_zero,zero_apply]
  have ori (i : I) (I₀ : i∈J) : g (w i • v i) o≤0 := by
    rcases (W i I₀).lt_or_eq with h|h
    · simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h.le (V i I₀ h).2.le
    · rw [←h,zero_smul,map_zero,zero_apply]
  obtain ⟨i,I₀,ip⟩ := pos
  have h₁ : g (w i • v i) o<0 := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg ip (V i I₀ ip).2
  have h₂ : g (w i • v i) (w i • v i)<0 := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg ip (mul_neg_of_pos_of_neg ip (V i I₀ ip).1)
  have negsum (f : I→ℝ) (N : ∀ j∈J,f j≤0) (J₀ : ∃ j∈J,f j<0) : (∑ j∈J,f j)<0 := by
    obtain ⟨j,Jj,Nj⟩ := J₀
    have P : 0<∑ j∈J,-f j := Finset.sum_pos' (fun k K=>neg_nonneg.mpr (N k K)) ⟨j,Jj,neg_pos.mpr Nj⟩
    rw [Finset.sum_neg_distrib] at P
    exact neg_pos.mp P
  change g (∑ j∈J,w j • v j) (∑ j∈J,w j • v j)<0 ∧ g (∑ j∈J,w j • v j) o<0
  simp only [map_sum,_root_.sum_apply]
  refine ⟨?_,negsum _ ori ⟨i,I₀,h₁⟩⟩
  have B (j : I) (J₀ : j∈J) : ∑ k∈J,g (w k • v k) (w j • v j)≤0 :=
    Finset.sum_nonpos (fun k K=>pair k j K J₀)
  exact negsum _ B ⟨i,I₀,negsum _ (fun k K=>pair k i K I₀) ⟨i,I₀,h₂⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_chart_constant_observer_is_future_near_center
#print axioms EMClassification.ClassificationInput.actualS1_same_original_future_weighted_finite_sum

