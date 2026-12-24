import TOD4_GRAPH_ACTUAL_FILLING_PIECEWISE_ELLIPTIC_OPERATOR_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_DERIVATIVE_R2
import TOD6_HORIZON_UNIFORM_ELLIPTIC

/-! A fixed compact actual chart buffer pays its own strict
ellipticity constant before any source or trial is chosen.
The minimum uses the true Euclidean direction sphere and the
same physical coefficient at each point. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open scoped Topology BigOperators
noncomputable section

theorem actualFilling_same_compact_buffer_uniform_ellipticity
    {X : Type*} [TopologicalSpace X] (K : Set X) (Kc : IsCompact K)
    (A : X→Matrix Ix3 Ix3 ℝ)
    (C : ∀ i j,ContinuousOn (fun x=>A x i j) K)
    (pos : ∀ x∈K,∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,A x i j*v j*v i)) :
    ∃ κ>0,∃ M≥κ,
      (∀ x∈K,∀ i j,|A x i j|≤M) ∧
      ∀ x∈K,∀ v : SpaceModel,κ*‖v‖^2≤∑ i : Ix3,∑ j : Ix3,A x i j*v j*v i := by
  classical
  let S := sphere (0:SpaceModel) 1
  let q := fun z : X×SpaceModel=>∑ i : Ix3,∑ j : Ix3,A z.1 i j*z.2 j*z.2 i
  have D (i : Ix3) : Continuous (fun z : X×SpaceModel=>z.2 i) := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    exact P.continuous.comp continuous_snd
  have qC : ContinuousOn q (K×ˢS) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((C i j).comp continuous_fst.continuousOn (fun z hz=>hz.1)).mul (D j).continuousOn).mul
      (D i).continuousOn
  have scale (x : X) (_hx : x∈K) (r : ℝ) (v : SpaceModel) : q (x,r • v)=r^2*q (x,v) := by
    unfold q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change A x i j*(r*v j)*(r*v i)=r^2*(A x i j*v j*v i)
    ring
  obtain ⟨κ,κ₀,ell⟩ := horizon_graph_uniform_positive_on_compact Kc q qC
    (fun x hx v vn=>pos x hx v (fun h=>by rw [h,norm_zero] at vn; exact zero_ne_one vn)) scale
  have b (i j : Ix3) := Kc.exists_bound_of_continuousOn (C i j)
  choose L H using b
  let M := κ+∑ i : Ix3,∑ j : Ix3,max (L i j) 0
  have Mκ : κ≤M := by
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>le_max_right _ _))
  have aB (y : X) (hy : y∈K) (i j : Ix3) : |A y i j|≤M := by
    have E := (by simpa only [Real.norm_eq_abs] using H i j y hy : |A y i j|≤L i j)
    have Q := (Finset.single_le_sum (fun k _=>le_max_right (L i k) 0) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>le_max_right (L k l) 0))
        (Finset.mem_univ i))
    exact ((E.trans (le_max_left _ _)).trans Q).trans (by dsimp [M];linarith only [κ₀])
  exact ⟨κ,κ₀,M,Mκ,aB,ell⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_compact_buffer_uniform_ellipticity
