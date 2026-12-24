import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import integration_tod3.SpinFiniteApproxCompact

/-! Actual L² step functions on the full cells used in C30R
§8. No truncated interior subcube replaces a boundary cell. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

abbrev RealL2 (μ : Measure X) := Lp ℝ 2 μ

theorem actual_realL2_norm_sq (f : RealL2 μ) : ‖f‖^2=∫ x,(f x)^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq (x:=f),MeasureTheory.L2.inner_def]
  simp [pow_two]

variable {I : Type*} [Fintype I]

def actualCellBasis (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) (i : I) : RealL2 μ :=
  indicatorConstLp 2 (hM i) (hF i) 1

def actualCellSpan (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) : Submodule ℝ (RealL2 μ) :=
  Submodule.span ℝ (Set.range (actualCellBasis cell hM hF))

def actualCellStep (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) (c : I→ℝ) : RealL2 μ :=
  ∑ i,c i • actualCellBasis cell hM hF i

theorem actual_cellStep_mem (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) (c : I→ℝ) :
    actualCellStep cell hM hF c ∈ actualCellSpan cell hM hF := by
  unfold actualCellStep
  apply Submodule.sum_mem
  intro i _
  exact (actualCellSpan cell hM hF).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

theorem actual_cellSpan_finite (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) :
    FiniteDimensional ℝ (actualCellSpan cell hM hF) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (actualCellBasis cell hM hF))

omit [Fintype I] in
theorem actual_L2_finite_sum_coe (E : Finset I) (f : I→RealL2 μ) :
    (fun x=>(∑ i∈E,f i) x)=ᵐ[μ] (fun x=>∑ i∈E,f i x) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert a E hAE IH =>
    simp only [Finset.sum_insert hAE]
    filter_upwards [Lp.coeFn_add (f a) (∑ i∈E,f i),IH] with x ex ih
    change (f a+(∑ i∈E,f i)) x=f a x+∑ i∈E,f i x
    exact ex.trans (congrArg (fun z : ℝ=>f a x+z) ih)

theorem actual_cellStep_coe (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) (c : I→ℝ) :
    actualCellStep cell hM hF c=ᵐ[μ] (fun x=>∑ i,(cell i).indicator (fun _=>c i) x) := by
  unfold actualCellStep
  have e (i : I) : (fun x=>(c i • actualCellBasis cell hM hF i) x)=ᵐ[μ]
      (fun x=>(cell i).indicator (fun _=>c i) x) := by
    filter_upwards [Lp.coeFn_smul (c i) (actualCellBasis cell hM hF i),
      indicatorConstLp_coeFn (μ:=μ) (p:=2) (hs:=hM i) (hμs:=hF i) (c:=(1:ℝ))] with x h₁ h₂
    change (c i • actualCellBasis cell hM hF i) x=(cell i).indicator (fun _=>c i) x
    change (c i • actualCellBasis cell hM hF i) x=c i*actualCellBasis cell hM hF i x at h₁
    change actualCellBasis cell hM hF i x=(cell i).indicator (fun _=>(1:ℝ)) x at h₂
    rw [h₁,h₂]
    by_cases h : x∈cell i
    · simp [h]
    · simp [h]
  have eAll : ∀ᵐ x ∂μ,∀ i,(c i • actualCellBasis cell hM hF i) x=
      (cell i).indicator (fun _=>c i) x := ae_all_iff.mpr e
  filter_upwards [actual_L2_finite_sum_coe Finset.univ (fun i=>c i • actualCellBasis cell hM hF i),eAll] with x h₁ h₂
  exact h₁.trans (Finset.sum_congr rfl (fun i _=>h₂ i))

theorem actual_cellStep_full_partition_price [IsFiniteMeasure μ]
    (cell : I→Set X) (hM : ∀ i,MeasurableSet (cell i))
    (hF : ∀ i,μ (cell i)≠∞) (cover : ∀ᵐ x ∂μ,∃ i,x∈cell i)
    (disj : Pairwise (fun i j=>Disjoint (cell i) (cell j))) (f : RealL2 μ) (c : I→ℝ) :
    ‖f-actualCellStep cell hM hF c‖^2=
      ∑ i,∫ x in cell i,(f x-c i)^2 ∂μ := by
  classical
  let a := actualCellStep cell hM hF c
  have aE := actual_cellStep_coe cell hM hF c
  have ar (i : I) : Integrable ((cell i).indicator (fun x=>(f x-c i)^2)) μ :=
    (((Lp.memLp f).sub (memLp_const (c i))).integrable_sq).indicator (hM i)
  have e : (fun x=>((f-a) x)^2)=ᵐ[μ] (fun x=>∑ i,(cell i).indicator (fun y=>(f y-c i)^2) x) := by
    filter_upwards [aE,cover,Lp.coeFn_sub f a] with x hx ⟨i,hi⟩ hdiff
    have hj (k : I) (hk : k≠i) : x∉cell k := fun h=>Set.disjoint_left.mp (disj hk) h hi
    have v : a x=c i := calc
      _ = ∑ k,(cell k).indicator (fun _=>c k) x := hx
      _ = _ := by
        rw [Finset.sum_eq_single i,indicator_of_mem hi]
        · intro k _ hki
          simp only [indicator_of_notMem (hj k hki)]
        · exact fun h=>False.elim (h (Finset.mem_univ _))
    change (f-a) x=f x-a x at hdiff
    rw [hdiff,v,Finset.sum_eq_single i,indicator_of_mem hi]
    · intro k _ hki
      simp only [indicator_of_notMem (hj k hki)]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  rw [actual_realL2_norm_sq,integral_congr_ae e,integral_finsetSum _ (fun i _=>ar i)]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_indicator (hM i)]

#print axioms actual_realL2_norm_sq
#print axioms actual_cellSpan_finite
#print axioms actual_cellStep_coe
#print axioms actual_cellStep_full_partition_price
end
end EMClassification.Tod3.SpinCompactness

