import TOD4_S1_ACTUAL_TRUE_BAND_SIDE_GLUE_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- For the actual new graph band it suffices to pay the
original side agreement near its relative frontier. Its
disagreement core has closed support inside that same band.
The complement gives the actual open outside patch and
the two assignments glue there. No smooth artificial rim
or globally defined smooth height is required. -/
theorem actualS1_agreement_near_the_true_band_frontier_constructs_the_actual_open_cover_and_its_closed_glued_interface
    {X : Type*} [TopologicalSpace X] (W P F : Set X) (d : X→ℝ)
    (Wo : IsOpen W) (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F)
    (dC : ContinuousOn d W)
    (rim : ∀ x∈frontier W,∀ᶠ y in 𝓝 x,y∈W→(d y<0↔y∈P)∧(0<d y↔y∈F)) :
    ∃ U : Set X,IsOpen U∧W∪U=univ ∧
      (∀ x∈W∩U,(d x<0↔x∈P)∧(0<d x↔x∈F))∧
      let P' := actualS1BandPast W U P d
      let F' := actualS1BandFuture W U F d
      let G := actualS1BandInterface W U P F d
      IsOpen P'∧IsOpen F'∧Disjoint P' F'∧IsClosed G∧ P'∪F'∪G=univ∧
        (∀ x∈W,(x∈P'↔d x<0)∧(x∈F'↔0<d x)∧(x∈G↔d x=0))∧
        ∀ x∈U,(x∈P'↔x∈P)∧(x∈F'↔x∈F)∧(x∈G↔x∉P∧x∉F) := by
  classical
  let good (x : X) := (d x<0↔x∈P)∧(0<d x↔x∈F)
  let A : Set X := {x | x∈W∧¬good x}
  have AW : A⊆W := fun _ X=>X.1
  have Z : closure A⊆W := by
    intro x X
    by_contra H
    have B : x∈frontier W := by
      rw [frontier,Wo.interior_eq]
      exact ⟨closure_mono AW X,H⟩
    have E : {y | y∈W→good y}∈𝓝 x := rim x B
    obtain ⟨y,Y,A'⟩ := mem_closure_iff_nhds.mp X _ E
    exact A'.2 (Y A'.1)
  let U := (closure A)ᶜ
  have Uo : IsOpen U := isClosed_closure.isOpen_compl
  have cov : W∪U=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases X : x∈closure A
    · exact Or.inl (Z X)
    · exact Or.inr X
  have read : ∀ x∈W∩U,good x := by
    intro x X
    by_contra G
    exact X.2 (subset_closure (show x∈A from ⟨X.1,G⟩))
  have uv : U∪W=univ := by rwa [union_comm]
  obtain ⟨pO,fO,sC,pF,C,W',U'⟩ :=
    actualS1_new_side_partition_glues_on_the_actual_open_band W U P F d Wo Uo Po Fo dC PF uv
      (fun x X=>(read x ⟨X.2,X.1⟩).1) (fun x X=>(read x ⟨X.2,X.1⟩).2)
  exact ⟨U,Uo,cov,read,pO,fO,pF,sC,C,W',U'⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_agreement_near_the_true_band_frontier_constructs_the_actual_open_cover_and_its_closed_glued_interface

