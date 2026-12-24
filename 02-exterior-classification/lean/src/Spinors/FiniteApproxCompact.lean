import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-! The C30R cube-averaging compactness step: a bounded family which
can be approximated uniformly at every scale in an actual
finite-dimensional subspace is totally bounded in the ambient
strong norm. This is used with finite cell indicators in L². -/
namespace EMClassification.Tod3.SpinCompactness

open Metric Set Filter
open scoped Topology

noncomputable section

theorem total_bounded_finite_approximants {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {M : ℝ}
    (bound : ∀ x∈s,‖x‖≤M)
    (fin : ∀ δ>0, ∃ K : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ K,
      ∀ x∈s,∃ y : K,‖x-(y:E)‖≤δ) :
    TotallyBounded s := by
  apply Metric.totallyBounded_iff.2
  intro ε ep
  let δ := ε/3
  have dp : 0<δ := by dsimp [δ]; linarith
  obtain ⟨K,Kh,approx⟩ := fin δ dp
  let _ : FiniteDimensional ℝ K := Kh
  let C := closedBall (0:K) (M+δ)
  have comp : IsCompact C := isCompact_closedBall _ _
  obtain ⟨g,gfin,gnet⟩ := Metric.totallyBounded_iff.1 comp.totallyBounded δ dp
  refine ⟨(fun i : K => (i:E)) '' g,gfin.image _,?_⟩
  intro x xs
  obtain ⟨y,err⟩ := approx x xs
  have xy : dist x (y:E)≤δ := by simpa [dist_eq_norm] using err
  have yC : y∈C := by
    change dist y 0≤M+δ
    change dist (y:E) 0≤M+δ
    calc
      _ ≤ dist (y:E) x+dist x 0 := dist_triangle _ _ _
      _ ≤ _ := by
        rw [dist_comm (y:E) x,dist_zero_right]
        linarith only [bound x xs,xy]
  obtain ⟨z,hz,zclose⟩ := mem_iUnion₂.mp (gnet yC)
  apply mem_iUnion₂.mpr
  refine ⟨(z:E),⟨z,hz,rfl⟩,?_⟩
  have yz : dist (y:E) (z:E)<δ := zclose
  have xz := dist_triangle x (y:E) (z:E)
  change dist x (z:E)<ε
  dsimp [δ] at dp xy yz
  linarith only [xz,ep,xy,yz]

/-- This is the subsequent strong subsequence, obtained in the whole
space, not a piecewise weak limit. -/
theorem strong_subsequence_of_finite_approximants {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {q : ℕ→E} {M : ℝ}
    (bound : ∀ j,‖q j‖≤M)
    (fin : ∀ δ>0, ∃ K : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ K,
      ∀ j,∃ y : K,‖q j-(y:E)‖≤δ) :
    ∃ z : E,∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (q ∘ j) atTop (𝓝 z) := by
  have TB : TotallyBounded (range q) := total_bounded_finite_approximants (M:=M)
    (by rintro _ ⟨i,rfl⟩; exact bound i)
    (fun δ hδ=>by
       obtain ⟨K,iK,hK⟩ := fin δ hδ
       exact ⟨K,iK,by rintro _ ⟨i,rfl⟩; exact hK i⟩)
  have co : IsCompact (closure (range q)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨TB.closure,isClosed_closure.isComplete⟩
  obtain ⟨z,_,j,jm,jz⟩ := co.isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall fun i=>subset_closure (mem_range_self i))
  exact ⟨z,j,jm,jz⟩

#print axioms strong_subsequence_of_finite_approximants
#print axioms total_bounded_finite_approximants

end
end EMClassification.Tod3.SpinCompactness
