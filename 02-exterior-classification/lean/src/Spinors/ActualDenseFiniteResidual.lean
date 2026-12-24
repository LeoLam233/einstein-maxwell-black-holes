import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! A uniform Hilbert residual family is compared to the target by
finite dense tests. This epsilon argument is the precise weak-limit
step: only bounds on the residual L² norm and its exact finite
pairings are used, not strong convergence or differentiability. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function
open scoped Topology
noncomputable section

theorem finite_span_test_support
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] (a : ι→E)
    {v : E} (hv : v∈Submodule.span ℝ (range a)) :
    ∃ J : Finset ι,v∈Submodule.span ℝ (a '' (J : Set ι)) := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨{i},Submodule.subset_span ⟨i,Finset.mem_singleton_self i,rfl⟩⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add x y _ _ X Y =>
    obtain ⟨J,hJ⟩ := X
    obtain ⟨K,hK⟩ := Y
    have A : a '' (J : Set ι)⊆a '' (↑(J∪K) : Set ι) :=
      image_mono (fun i hi=>Finset.mem_union_left K hi)
    have B : a '' (K : Set ι)⊆a '' (↑(J∪K) : Set ι) :=
      image_mono (fun i hi=>Finset.mem_union_right J hi)
    exact ⟨J∪K,Submodule.add_mem _ (Submodule.span_mono A hJ) (Submodule.span_mono B hK)⟩
  | smul c x _ X =>
    obtain ⟨J,hJ⟩ := X
    exact ⟨J,Submodule.smul_mem _ c hJ⟩

theorem dense_finite_residual_pairing {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι→E) (d : (Submodule.span ℝ (range a)).topologicalClosure=⊤)
    (z f : E) (M : ℝ) (M₀ : 0≤M)
    (eq : ∀ J : Finset ι,∃ R : E,‖R‖≤M ∧ inner ℝ z R=0 ∧
      ∀ j∈J,inner ℝ (a j) R=inner ℝ (a j) f) :
    inner ℝ z f=0 := by
  let S := Submodule.span ℝ (range a)
  by_contra H
  let C := ‖f‖+M+1
  have C₀ : 0<C := by dsimp [C]; linarith [norm_nonneg f]
  let ε := |inner ℝ z f|/C
  have ε₀ : 0<ε := div_pos (abs_pos.mpr H) C₀
  have Z : z∈closure (S : Set E) := by
    change z∈S.topologicalClosure
    change S.topologicalClosure=⊤ at d
    rw [d]
    trivial
  obtain ⟨v,hv,hvz⟩ := Metric.mem_closure_iff.mp Z ε ε₀
  obtain ⟨I,hI⟩ := finite_span_test_support a hv
  obtain ⟨R,hR,hzR,eqR⟩ := eq I
  have hVR : inner ℝ v (f-R)=0 := by
    clear hv hvz
    induction hI using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,hi,rfl⟩ := hw
      rw [inner_sub_right,eqR i hi,sub_self]
    | zero => simp
    | add x y _ _ X Y => rw [inner_add_left,X,Y,add_zero]
    | smul c x _ X => rw [real_inner_smul_left,X,mul_zero]
  have br : ‖f-R‖≤C := (norm_sub_le _ _).trans (by dsimp [C]; linarith)
  have bd : ‖z-v‖<ε := by simpa only [dist_eq_norm] using hvz
  have rwI : inner ℝ z f=inner ℝ (z-v) (f-R) := by
    rw [inner_sub_left,inner_sub_right,hzR,sub_zero,hVR,sub_zero]
  have Q : |inner ℝ z f| < |inner ℝ z f| := by
    calc
      |inner ℝ z f|=|inner ℝ (z-v) (f-R)| := congrArg abs rwI
      _ ≤ ‖z-v‖*‖f-R‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z-v‖*C := mul_le_mul_of_nonneg_left br (norm_nonneg _)
      _ < ε*C := mul_lt_mul_of_pos_right bd C₀
      _ = |inner ℝ z f| := div_mul_cancel₀ _ C₀.ne'
  exact (lt_irrefl _) Q

#print axioms finite_span_test_support
#print axioms dense_finite_residual_pairing
end
end EMClassification.Tod3.SpinWeak
