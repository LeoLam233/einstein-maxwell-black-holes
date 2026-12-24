import C30RSeatEndsDegreeCountsSheets
import Mathlib.Topology.Maps.Proper.Basic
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

open MeasureTheory
open scoped BigOperators

/-- The compact shelf to cover is exactly the inverse image of the one
actual target support under the original proper projection. In particular
no finite cover of the whole source, common compact bound on the graph
heights, global source/target change-of-variables identity, or regular
value is assumed. Rooms are selected only after their native target test. -/
theorem originalEnd_one_true_compact_test_outside_the_image_of_the_source_core_constructs_its_own_finite_source_chart_ledger_and_has_precisely_one_physical_reference_inverse_branch
    {X Q I:Type*}[TopologicalSpace X][TopologicalSpace Q][MeasurableSpace X][BorelSpace X]
    [Fintype I](Y:I→Type*)[∀i,MeasurableSpace (Y i)](B:I→Type*)[∀i,Fintype (B i)]
    (π:X→Q)(pp:IsProperMap π)(L:Set Q)(compact:IsCompact L)
    (O:I→Set X)(disj:Pairwise (fun i j=>Disjoint (O i) (O j)))(core:Set X)
    (away:Disjoint (π '' core) L)(trunc:∀x∉core,∃i,x∈O i)
    (μ:Measure X)(ν:∀i,Measure (Y i))(G:∀i,Y i→X)(gm:∀i,Measurable (G i))
    (F:X→ℝ)(hf:Integrable F μ)(Foff:∀x,π x∉L→F x=0)(degree:(∫x,F x ∂μ)=1)
    (b:∀i,Y i→Q)(v:∀i,Y i→ℝ)(H:∀i,Y i→Y i)(g:∀i,B i→Y i→ℝ)
    (reference:∀i j t,g i j t≠0→b i t∈L)
    (s1:∀i j s,g i j (H i s)≠0→G i s∈O i ∧ π (G i s)=b i (H i s))
    (mass:∀i j,(∫t,g i j t ∂(ν i))=1)
    (warp:∀i j,let k:=fun t=>(1-v i t)*g i j (H i t)
      Integrable k (ν i)∧(∫t,k t ∂(ν i))=∫t,g i j t ∂(ν i)):
    let w:=fun i s=>(1-v i s)*∑j,g i j (H i s)
    (∀i,∀x∈O i,π x∈L→∃U:Set X,x∈U∧IsOpen U∧U⊆O i∧
      ∀Z:Set X,MeasurableSet Z→Z⊆U→
        (∫z in Z,F z ∂μ)=∫s in (G i) ⁻¹' Z,w i s ∂(ν i))→
    Fintype.card (Sigma B)=1:=by
  classical
  intro w localRead
  let shelf:=π ⁻¹' L
  have compactShelf:IsCompact shelf:=pp.isCompact_preimage compact
  have coverPoint(x:shelf):∃i,x.val∈O i:=by
    apply trunc x.val
    intro inCore
    exact Set.disjoint_left.mp away ⟨x.val,inCore,rfl⟩ x.property
  choose i inside using coverPoint
  have room(x:shelf):∃U:Set X,x.val∈U∧IsOpen U∧U⊆O (i x)∧
      ∀Z:Set X,MeasurableSet Z→Z⊆U→
        (∫z in Z,F z ∂μ)=∫s in (G (i x)) ⁻¹' Z,w (i x) s ∂(ν (i x)):=
    localRead (i x) x.val (inside x) x.property
  choose U inU openU own chart using room
  obtain ⟨A,coverA⟩:=compactShelf.elim_finite_subcover U openU
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,inU ⟨x,hx⟩⟩)
  let n:=Fintype.card A
  let e:A≃Fin n:=Fintype.equivFin A
  let q:=fun j:Fin n=>(e.symm j).val
  let W:=fun j:Fin n=>U (q j)
  let tag:=fun j:Fin n=>i (q j)
  have covered(x:X)(h:x∈shelf):∃j,x∈W j:=by
    obtain ⟨p,hp⟩:=mem_iUnion.mp (coverA h)
    obtain ⟨pA,hU⟩:=mem_iUnion.mp hp
    let w':A:=⟨p,pA⟩
    exact ⟨e w',by simpa [W,q,e.symm_apply_apply] using hU⟩
  have Fhit(x:X)(hx:F x≠0):∃j,x∈W j:=by
    apply covered
    by_contra no
    exact hx (Foff x no)
  have realHit(k:I)(s:Y k)(nz:w k s≠0):G k s∈O k ∧ G k s∈shelf:=by
    have any:∃j,g k j (H k s)≠0:=by
      by_contra nn
      push_neg at nn
      apply nz
      change (1-v k s)*∑j,g k j (H k s)=0
      simp [nn]
    obtain ⟨j,nj⟩:=any
    obtain ⟨og,eq⟩:=s1 k j s nj
    refine ⟨og,?_⟩
    change π (G k s)∈L;rw [eq];exact reference k j _ nj
  have certified:=originalEnd_the_actual_signed_degree_one_and_the_native_local_chart_tests_force_exactly_one_genuine_reference_sheet_without_regular_values_of_the_section
    Y B μ ν G gm F hf degree v H g mass warp n W (fun j=>(openU (q j)).measurableSet) tag
  apply certified Fhit (fun k s h=>covered _ (realHit k s h).2) _ (fun j=>chart (q j))
  intro k s nz j h
  by_contra ne
  exact Set.disjoint_left.mp (disj ne) (own (q j) h) (realHit k s nz).1
end
end EMClassification
#print axioms EMClassification.originalEnd_one_true_compact_test_outside_the_image_of_the_source_core_constructs_its_own_finite_source_chart_ledger_and_has_precisely_one_physical_reference_inverse_branch
