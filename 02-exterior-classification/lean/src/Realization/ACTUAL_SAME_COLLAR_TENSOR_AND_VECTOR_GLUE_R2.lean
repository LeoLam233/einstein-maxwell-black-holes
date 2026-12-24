import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_SET_R5
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Actual tensor/field descent on the same glued set. The local
frame maps are the differentials of its actual chart inclusions;
overlap matching is tensorial, never equality of bare matrices. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false

variable {E X I:Type*} {C:I→Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [∀i,TopologicalSpace (C i)]

def originalGluedCovariantTwo
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E)
    (Gx:X→E→E→ℝ) (Gc:∀i,C i→E→E→ℝ) :
    Space e→E→E→ℝ
  | Sum.inl x=>fun u v=>Gx x ((Jx x).symm u) ((Jx x).symm v)
  | Sum.inr ⟨i,⟨c,_⟩⟩=>fun u v=>Gc i c ((Jc i c).symm u) ((Jc i c).symm v)

def originalGluedContravariantOne
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E)
    (Tx:X→E) (Tc:∀i,C i→E) :
    Space e→E
  | Sum.inl x=>Jx x (Tx x)
  | Sum.inr ⟨i,⟨c,_⟩⟩=>Jc i c (Tc i c)

theorem original_glued_covariant_two_reads_exactly_both_physical_pieces
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E) (D:∀i,C i→E→L[ℝ]E)
    (Gx:X→E→E→ℝ) (Gc:∀i,C i→E→E→ℝ)
    (comp:∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (D i c u))
    (overlap:∀i c,c∈(e i).source→∀u v,Gx (e i c) (D i c u) (D i c v)=Gc i c u v) :
    let G:=originalGluedCovariantTwo e Jx Jc Gx Gc
    (∀ x u v,G (exteriorIncl e x) (Jx x u) (Jx x v)=Gx x u v) ∧
    (∀ i c u v,G (collarIncl e i c) (Jc i c u) (Jc i c v)=Gc i c u v) := by
  intro G
  have X (x:X) (u v:E) : G (exteriorIncl e x) (Jx x u) (Jx x v)=Gx x u v := by
    change Gx x ((Jx x).symm (Jx x u)) ((Jx x).symm (Jx x v))=_
    rw [(Jx x).symm_apply_apply,(Jx x).symm_apply_apply]
  refine ⟨X,fun i c u v=>?_⟩
  by_cases H:c∈(e i).source
  · rw [collarIncl_agrees e i c H,comp i c H u,comp i c H v,X]
    exact overlap i c H u v
  · rw [collarIncl_beyond e i c H]
    change Gc i c ((Jc i c).symm (Jc i c u)) ((Jc i c).symm (Jc i c v))=_
    rw [(Jc i c).symm_apply_apply,(Jc i c).symm_apply_apply]

theorem original_glued_contravariant_one_reads_exactly_both_physical_pieces
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E) (D:∀i,C i→E→L[ℝ]E)
    (Tx:X→E) (Tc:∀i,C i→E)
    (comp:∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (D i c u))
    (overlap:∀i c,c∈(e i).source→D i c (Tc i c)=Tx (e i c)) :
    let T:=originalGluedContravariantOne e Jx Jc Tx Tc
    (∀x,T (exteriorIncl e x)=Jx x (Tx x)) ∧
    (∀i c,T (collarIncl e i c)=Jc i c (Tc i c)) := by
  intro T
  refine ⟨fun _=>rfl,fun i c=>?_⟩
  by_cases H:c∈(e i).source
  · rw [collarIncl_agrees e i c H,comp i c H,overlap i c H]
    rfl
  · rw [collarIncl_beyond e i c H]
    rfl

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_covariant_two_reads_exactly_both_physical_pieces
#print axioms EMClassification.ConverseGlue.original_glued_contravariant_one_reads_exactly_both_physical_pieces

