import TOD4_CORNER_ACTUAL_S1_SIGNED_PROPER_STOKES_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open MeasureTheory Tod4 Tod3.SpinClifford
open scoped BigOperators
/-- Both the section and every reference collar must be counted exactly once.
There is no partition law among the hypotheses: the measurable partition is
made on this very section by first membership in the finite source cover.
The chart comparison can then be used with nonsmooth indicator weights,
which do not differentiate the possibly critical angular graph. -/
theorem originalEnd_the_finite_local_source_to_collar_integral_comparisons_on_the_actual_working_rooms_pay_the_global_signed_sum
    {X I:Type*}[MeasurableSpace X][Fintype I]
    (Y:I→Type*)[∀i,MeasurableSpace (Y i)]
    (μ:Measure X)(ν:∀i,Measure (Y i))(G:∀i,Y i→X)(gm:∀i,Measurable (G i))
    (F:X→ℝ)(hf:Integrable F μ)(w:∀i,Y i→ℝ)(hw:∀i,Integrable (w i) (ν i))
    (n:ℕ)(W:Fin n→Set X)(wm:∀j,MeasurableSet (W j))(tag:Fin n→I)
    (hits:∀x,F x≠0→∃j,x∈W j)
    (hits':∀i s,w i s≠0→∃j,G i s∈W j)
    (sides:∀i s,w i s≠0→∀j,G i s∈W j→tag j=i)
    (charts:∀j,∀Z:Set X,MeasurableSet Z→Z⊆W j→
      (∫x in Z,F x ∂μ)=∫s in (G (tag j)) ⁻¹' Z,w (tag j) s ∂(ν (tag j))):
    (∫x,F x ∂μ)=∑i,∫s,w i s ∂(ν i):=by
  classical
  let D:=fun j:Fin n=>W j \ ⋃ k:Fin n, ⋃ (_:k<j),W k
  have dm(j:Fin n):MeasurableSet (D j):=
    (wm j).diff (MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun _=>wm k)
  have sub(j:Fin n):D j⊆W j:=fun _ h=>h.1
  have sole(x:X)(hit:∃j,x∈W j):∃j,x∈D j∧∀k,x∈D k→k=j:=by
    let f:=Finset.univ.filter (fun j:Fin n=>x∈W j)
    have m(j:Fin n):j∈f↔x∈W j:=by simp [f]
    obtain ⟨j,hj⟩:=hit
    have fn:f.Nonempty:=⟨j,(m j).mpr hj⟩
    let b:=f.min' fn
    have mb:x∈W b:=(m _).mp (f.min'_mem fn)
    have low(k:Fin n)(h:x∈W k):b≤k:=Finset.min'_le f k ((m k).mpr h)
    refine ⟨b,⟨mb,?_⟩,?_⟩
    · intro hx
      obtain ⟨k,hu⟩:=mem_iUnion.mp hx
      obtain ⟨lt,inc⟩:=mem_iUnion.mp hu
      exact (not_lt_of_ge (low _ inc)) lt
    · intro k hk
      have le:=low k hk.1
      by_contra ne
      have lt:b<k:=lt_of_le_of_ne le (Ne.symm ne)
      exact hk.2 (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨lt,mb⟩⟩)
  have eqX(x:X):F x=∑j,(D j).indicator F x:=by
    by_cases z:F x=0
    · symm
      rw [z]
      apply Finset.sum_eq_zero
      intro j _
      by_cases h:x∈D j
      · rw [indicator_of_mem h,z]
      · exact indicator_of_notMem h F
    · obtain ⟨j,hj,unique⟩:=sole x (hits x z)
      symm
      rw [Finset.sum_eq_single j,indicator_of_mem hj]
      · intro k _ nk
        exact indicator_of_notMem (fun m=>nk (unique k m)) F
      · simp
  let part:=fun (i:I)(j:Fin n)(s:Y i)=>
    if tag j=i then ((G i) ⁻¹' D j).indicator (w i) s else 0
  have pi(i:I)(j:Fin n):Integrable (part i j) (ν i):=by
    by_cases eq:tag j=i
    · simpa [part,eq] using (hw i).indicator (gm i (dm j))
    · simp [part,eq]
  have eqY(i:I)(s:Y i):w i s=∑j,part i j s:=by
    by_cases z:w i s=0
    · symm
      rw [z]
      apply Finset.sum_eq_zero
      intro j _
      by_cases eq:tag j=i <;> by_cases mem:G i s∈D j <;>
        simp [part,eq,Set.indicator,mem,z]
    · obtain ⟨j,hj,unique⟩:=sole (G i s) (hits' i s z)
      have same:=sides i s z j (sub j hj)
      symm
      rw [Finset.sum_eq_single j]
      · simp [part,same,show s∈G i ⁻¹' D j from hj]
      · intro k _ nk
        have h:s∉G i ⁻¹' D k:=fun t=>nk (unique _ t)
        by_cases e:tag k=i <;> simp [part,e,h]
      · simp
  have local' (j:Fin n):(∫x,(D j).indicator F x ∂μ)=∑i,∫s,part i j s ∂(ν i):=by
    rw [integral_indicator (dm j),charts j (D j) (dm j) (sub j),Finset.sum_eq_single (tag j)]
    · simp only [part,if_pos rfl,integral_indicator (gm (tag j) (dm j))]
    · intro i _ ne
      simp [part,Ne.symm ne]
    · simp
  calc
    (∫x,F x ∂μ)=∫x,∑j,(D j).indicator F x ∂μ:=
      integral_congr_ae (Eventually.of_forall eqX)
    _=∑j,∫x,(D j).indicator F x ∂μ:=
      integral_finsetSum _ (fun j _=>hf.indicator (dm j))
    _=∑j,∑i,∫s,part i j s ∂(ν i):=Finset.sum_congr rfl (fun j _=>local' j)
    _=∑i,∑j,∫s,part i j s ∂(ν i):=Finset.sum_comm
    _=∑i,∫s,w i s ∂(ν i):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [←integral_finsetSum _ (fun j _=>pi i j)]
      exact integral_congr_ae (Eventually.of_forall fun s=>(eqY i s).symm)

/-- The topology of the reference fibres now follows from a unit test, even
if the actual section projection is critical on a large subset. The local
input is its tested physical chart comparison on arbitrary measurable
subpieces; a total sheet count or global equality is not assumed. -/
theorem originalEnd_the_actual_signed_degree_one_and_the_native_local_chart_tests_force_exactly_one_genuine_reference_sheet_without_regular_values_of_the_section
    {X I:Type*}[MeasurableSpace X][Fintype I]
    (Y:I→Type*)[∀i,MeasurableSpace (Y i)](B:I→Type*)[∀i,Fintype (B i)]
    (μ:Measure X)(ν:∀i,Measure (Y i))(G:∀i,Y i→X)(gm:∀i,Measurable (G i))
    (F:X→ℝ)(hf:Integrable F μ)(deg:(∫x,F x ∂μ)=1)
    (v:∀i,Y i→ℝ)(L:∀i,Y i→Y i)(g:∀i,B i→Y i→ℝ)
    (mass:∀i b,(∫z,g i b z ∂(ν i))=1)
    (warp:∀i b,let k:=fun s=>(1-v i s)*g i b (L i s)
      Integrable k (ν i)∧(∫s,k s ∂(ν i))=∫s,g i b s ∂(ν i))
    (n:ℕ)(W:Fin n→Set X)(wm:∀j,MeasurableSet (W j))(tag:Fin n→I):
    let w:=fun i s=>(1-v i s)*∑b,g i b (L i s)
    (∀x,F x≠0→∃j,x∈W j)→(∀i s,w i s≠0→∃j,G i s∈W j)→
    (∀i s,w i s≠0→∀j,G i s∈W j→tag j=i)→
    (∀j,∀Z:Set X,MeasurableSet Z→Z⊆W j→
      (∫x in Z,F x ∂μ)=∫s in (G (tag j)) ⁻¹' Z,w (tag j) s ∂(ν (tag j)))→
    Fintype.card (Sigma B)=1:=by
  classical
  intro w sx sy sides charts
  let k:=fun (i:I)(b:B i)(s:Y i)=>(1-v i s)*g i b (L i s)
  have wk(i:I):w i=fun s=>∑b,k i b s:=funext (fun s=>Finset.mul_sum _ _ _)
  have wi(i:I):Integrable (w i) (ν i):=by
    rw [wk]
    exact integrable_finsetSum _ (fun b _=>(warp i b).1)
  have cost(i:I):(∫s,w i s ∂(ν i))=(Fintype.card (B i):ℝ):=by
    rw [wk,integral_finsetSum _ (fun b _=>(warp i b).1)]
    calc
      _=∑_b:B i,(1:ℝ):=Finset.sum_congr rfl (fun b _=>(warp i b).2.trans (mass i b))
      _=_:=by simp
  have one:=originalEnd_the_finite_local_source_to_collar_integral_comparisons_on_the_actual_working_rooms_pay_the_global_signed_sum
    Y μ ν G gm F hf w wi n W wm tag sx sy sides charts
  rw [deg] at one
  have cards:(∑i,(Fintype.card (B i):ℝ))=1:=by
    calc
      _=∑i,∫s,w i s ∂(ν i):=Finset.sum_congr rfl (fun i _=>(cost i).symm)
      _=1:=one.symm
  rw [Fintype.card_sigma]
  exact_mod_cast cards
end
end EMClassification
#print axioms EMClassification.originalEnd_the_actual_signed_degree_one_and_the_native_local_chart_tests_force_exactly_one_genuine_reference_sheet_without_regular_values_of_the_section
