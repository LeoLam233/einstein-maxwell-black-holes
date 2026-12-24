import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PHYSICAL_PARTITION_APPROX
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_FINITE_PHYSICAL_MASKS_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_MASKED_PHYSICAL_HOLDER_OVERLAP_R3

/-! Approximate the same original globally continuous compact
load by smooth physical scalars. Its actual finite-chart
C^α bound stays uniform, including when two different native
charts overlap. There is no strong C^α density assertion. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [SecondCountableTopology B] [IsManifold CutModel ∞ B] [CompactSpace B]
  [Fintype κ]

theorem actualFilling_local_written_Holder_finite_sum {J : Type*}
    (T : Set SpaceModel) (s : Finset J) (α : ℝ) (g : J→SpaceModel→ℝ) (C : J→ℝ)
    (H : ∀ j∈s,ActualGraphLocalScalarHolderBound T α (C j) (g j)) :
    ActualGraphLocalScalarHolderBound T α (∑ j∈s,C j) (fun x=>∑ j∈s,g j x) := by
  constructor
  · intro x hx
    change |∑ j∈s,g j x|≤_
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj=>(H j hj).1 x hx))
  · intro x hx y hy
    change |(∑ j∈s,g j x)-(∑ j∈s,g j y)|≤_
    rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj=>(H j hj).2 x hx y hy))
set_option maxHeartbeats 2400000 in
theorem actualFilling_native_actual_full_Holder_load_uniform_smooth_approximation
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (eC : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart i) (A.chart i).source)
    (eI : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart i).symm (A.chart i).target)
    (E : κ→OpenPartialHomeomorph B SpaceModel) (T : κ→Set SpaceModel)
    (eT : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (E i).symm (E i).target)
    (Tt : ∀ i,T i⊆(E i).target)
    (Co : ∀ i,IsCompact (T i)) (Cv : ∀ i,Convex ℝ (T i))
    (D : ∀ i x,x∈T i→∀ y,y∈T i→‖x-y‖≤1) :
    ∃ C≥0,∀ f : B→ℝ,∀ L≥0,
      (∀ i,ActualGraphLocalScalarHolderBound (A.core i) α L (f∘(A.chart i).symm)) →
      ∃ u : ℕ→B→ℝ,
        (∀ n,ContMDiff CutModel 𝓘(ℝ) ∞ (u n)) ∧ TendstoUniformly u f atTop ∧
        (∀ n x,|u n x|≤C*L) ∧
        ∀ n i,ActualGraphLocalScalarHolderBound (T i) α (C*L) (u n∘(E i).symm) := by
  classical
  obtain ⟨N,⟨W⟩⟩ := actualFilling_true_finite_Holder_cores_supply_physical_masks A
  let e := fun j : N=>A.chart (W.label j)
  choose K K₀ localQ using fun j : N=>
    actualFilling_physical_partition_term_has_written_smooth_approximation (e j) (eI (W.label j))
      (A.core (W.label j)) (W.first j) (W.firstSmooth j) (W.firstCompact j) (W.firstCore j) α α₀ α₁
  choose M M₀ patch using fun (j : N) (i : κ)=>
    actualFilling_masked_physical_load_uniform_Holder_on_true_overlap (e j) (E i)
      (eC (W.label j)) (eT i) (T i) (Co i) (Cv i) (Tt i) (D i)
      (W.second j) (W.secondSmooth j) (W.secondSource j) α α₀ α₁
  let P := ∑ j : N,2*K j
  let P' := ∑ i : κ,∑ j : N,M j i*(2*K j)
  let C := P+P'
  have P₀ : 0≤P := Finset.sum_nonneg (fun j _=>mul_nonneg (by norm_num) (K₀ j))
  have P'₀ : 0≤P' := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
    (fun j _=>mul_nonneg (M₀ j i) (mul_nonneg (by norm_num) (K₀ j))))
  refine ⟨C,add_nonneg P₀ P'₀,?_⟩
  intro f L L₀ F
  choose q qC qT qH using fun j : N=>localQ j f L L₀ (F (W.label j))
  let v := fun (j : N) n x=>W.second j x*q j n (e j x)
  let u := fun n x=>∑ j : N,v j n x
  let f₀ := fun (j : N) x=>W.first j x*f x
  have vl (j : N) : TendstoUniformly (v j) (f₀ j) atTop :=
    actualFilling_masked_chart_uniform_limit_is_original_partition_term (e j) (W.second j)
      (W.first j) f (W.secondSource j) (W.secondRange j)
      ((W.firstCore j).trans inter_subset_left) (W.secondOne j) (q j) (qT j)
  have fsum (x : B) : (∑ j : N,f₀ j x)=f x := by
    change (∑ j : N,W.first j x*f x)=f x
    rw [←Finset.sum_mul,W.one,one_mul]
  have vC (j : N) (n : ℕ) : ContMDiff CutModel 𝓘(ℝ) ∞ (v j n) :=
    actualFilling_masked_written_smooth_is_original_physical_smooth (e j)
      (eC (W.label j)) (W.second j) (W.secondSmooth j) (W.secondSource j) (q j n) (qC j n)
  have uC (n : ℕ) (J : Finset N) : ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>∑ j∈J,v j n x) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contMDiff_const (c:=(0:ℝ)))
    | @insert j T hj ih =>
      have C : (fun x=>∑ k∈insert j T,v k n x)=v j n+(fun x=>∑ k∈T,v k n x) := by
        funext x
        rw [Finset.sum_insert hj]
        rfl
      rw [C]
      exact (vC j n).add ih
  refine ⟨u,fun n=>uC n Finset.univ,?_,?_,?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε ε₀
    let c : ℝ := Fintype.card N
    have c₀ : 0≤c := by dsimp [c]; positivity
    let d := ε/(c+1)
    have d₀ : 0<d := div_pos ε₀ (by positivity)
    have Df (j : N) : ∀ᶠ n in atTop,∀ x,dist (f₀ j x) (v j n x)<d :=
      Metric.tendstoUniformly_iff.mp (vl j) d d₀
    filter_upwards [Filter.eventually_all.mpr Df] with n nD x
    rw [Real.dist_eq,←fsum x]
    change |(∑ j : N,f₀ j x)-(∑ j : N,v j n x)|<ε
    rw [←Finset.sum_sub_distrib]
    have key : c*d<ε := by
      have J : d*(c+1)=ε := div_mul_cancel₀ _ (by positivity : c+1≠0)
      nlinarith only [J,d₀]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_lt key
    rw [show c*d=(∑ _j : N,d) by simp [c]]
    exact Finset.sum_le_sum (fun j _=>by simpa only [Real.dist_eq] using (nD j x).le)
  · intro n x
    have b (j : N) : |v j n x|≤(2*K j)*L := by
      unfold v
      rw [abs_mul,abs_of_nonneg (W.secondRange j x).1]
      exact (mul_le_mul_of_nonneg_right (W.secondRange j x).2 (abs_nonneg _)).trans
        (by simpa only [one_mul] using (qH j n).1 (e j x))
    calc
      |u n x|≤∑ j : N,|v j n x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : N,(2*K j)*L := Finset.sum_le_sum (fun j _=>b j)
      _ = P*L := (Finset.sum_mul ..).symm
      _ ≤ C*L := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right P'₀) L₀
  · intro n i
    let Z := ∑ j : N,M j i*(2*K j)
    have jp (j : N) : ActualGraphLocalScalarHolderBound (T i) α (M j i*((2*K j)*L))
        (v j n∘(E i).symm) :=
      patch j i (q j n) ((2*K j)*L) (mul_nonneg (mul_nonneg (by norm_num) (K₀ j)) L₀) (qH j n)
    have H := actualFilling_local_written_Holder_finite_sum (T i) Finset.univ α
      (fun j : N=>v j n∘(E i).symm) (fun j=>M j i*((2*K j)*L)) (fun j _=>jp j)
    have eprice : (∑ j : N,M j i*((2*K j)*L))=Z*L := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [eprice] at H
    have zJ : Z≤P' := Finset.single_le_sum
      (f:=fun i=>∑ j : N,M j i*(2*K j))
      (fun i _=>Finset.sum_nonneg
        (fun j _=>mul_nonneg (M₀ j i) (mul_nonneg (by norm_num) (K₀ j)))) (Finset.mem_univ i)
    exact actualGraph_Holder_local_mono_constant _ _ _ _ (mul_le_mul_of_nonneg_right
      (zJ.trans (le_add_of_nonneg_left P₀)) L₀) _ H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_local_written_Holder_finite_sum
#print axioms EMClassification.Tod4.actualFilling_native_actual_full_Holder_load_uniform_smooth_approximation