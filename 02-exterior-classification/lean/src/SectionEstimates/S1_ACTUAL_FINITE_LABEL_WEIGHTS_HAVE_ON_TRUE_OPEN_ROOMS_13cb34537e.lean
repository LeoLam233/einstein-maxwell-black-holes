import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_LABEL_ADMITS_NATIVE_SMOOTH_BUMP_R2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace L]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1300000 in
/-- Choose a single finite partition on a compact piece of the
actual separated space. Every weight has a smooth native ambient
representative at each individual label where the partition is
defined; a weight supported on one label patch vanishes near each
other label outside its own closed supporting patch. -/
theorem ClassificationInput.actualS1_separated_compact_weights_have_smooth_representatives_on_actual_open_ambient_rooms
    (H : ClassificationInput (M:=M) (S:=S)) (π : L→M) (πc : Continuous π)
    (K : Set L) (Kc : IsCompact K)
    (V Q : K→Set L) (Vo : ∀ k,IsOpen (V k)) (Qc : ∀ k,IsClosed (Q k))
    (QV : ∀ k,Q k⊆V k) (inside : ∀ k : K,k.val∈interior (Q k))
    (inj : ∀ k,IsEmbedding (fun z : ↥(V k)=>π z)) :
    ∃ (O : Set L) (J : Finset K) (w : K→L→ℝ),
      IsOpen O ∧ K⊆O ∧
      (∀ i∈J,ContinuousOn (w i) O ∧ tsupport (w i)⊆Q i ∧ ∀ x∈O,0≤w i x) ∧
      (∀ x∈O,∑ i∈J,w i x=1) ∧
      ∀ i∈J,∀ x∈O,∃ (b : M→ℝ) (U : Set M),
        IsOpen U ∧ π x∈U ∧ ContMDiffOn STModel 𝓘(ℝ) ∞ b U ∧
        w i=ᶠ[𝓝 x] b ∘ π := by
  classical
  choose φ φc φs φone φI φrep using fun k : K=>H.actualS1_branch_supported_smooth_native_bump
    π πc (V k) (Q k) (Vo k) (Qc k) (QV k) (inj k) k.val (inside k)
  let U := fun k=>interior {x | φ k x=1}
  have Kcov : K⊆⋃ k : K,U k := fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,
    mem_interior_iff_mem_nhds.mpr (φone ⟨x,X⟩)⟩
  obtain ⟨J,JJ⟩ := Kc.elim_finite_subcover U (fun _=>isOpen_interior) Kcov
  let s := fun x=>∑ i∈J,φ i x
  have S (N : Finset K) : Continuous (fun x=>∑ i∈N,φ i x) := by
    induction N using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const (y:=(0:ℝ)))
    | @insert i N h IH =>
      simp only [Finset.sum_insert h]
      exact (φc i).add IH
  have sc : Continuous s := S J
  let O := {x | 0<s x}
  have Oo : IsOpen O := isOpen_lt continuous_const sc
  have KO : K⊆O := by
    intro x X
    obtain ⟨i,I⟩ := mem_iUnion.mp (JJ X)
    obtain ⟨iJ,iU⟩ := mem_iUnion.mp I
    have Ux : x∈interior {y : L | φ i y=1} := iU
    have p : φ i x=1 := (show x∈{y : L | φ i y=1} from interior_subset Ux)
    have q : φ i x≤s x := Finset.single_le_sum (fun j _=>(φI j x).1) iJ
    rw [p] at q
    exact zero_lt_one.trans_le q
  let w := fun i x=>φ i x/s x
  have ambientSum (N : Finset K) (x : L) :
      ∃ b : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ b ∧
        (fun y=>∑ i∈N,φ i y)=ᶠ[𝓝 x] b ∘ π := by
    induction N using Finset.induction_on with
    | empty =>
      refine ⟨fun _=>0,contMDiff_const,?_⟩
      exact Eventually.of_forall (fun y=>by simp)
    | @insert i N iN IH =>
      obtain ⟨a,aS,aE⟩ := φrep i x
      obtain ⟨b,bS,bE⟩ := IH
      refine ⟨fun y=>a y+b y,aS.add bS,?_⟩
      filter_upwards [aE,bE] with y A B
      simp only [Finset.sum_insert iN]
      exact congrArg₂ (·+·) A B
  refine ⟨O,J,w,Oo,KO,?_,?_,?_⟩
  · intro i _I
    have q : tsupport (w i)⊆Q i := by
      apply closure_minimal _ (Qc i)
      intro x X
      apply φs i
      apply subset_tsupport
      intro Z
      exact X (by simp [w,Z])
    exact ⟨(φc i).continuousOn.div sc.continuousOn (fun x X=>(show 0<s x from X).ne'),
      q,fun x X=>div_nonneg (φI i x).1 (show 0≤s x from (show 0<s x from X).le)⟩
  · intro x X
    change (∑ i∈J,φ i x/s x)=1
    rw [←Finset.sum_div]
    exact div_self (show 0<s x from X).ne'
  · intro i _I x X
    obtain ⟨a,aS,aE⟩ := φrep i x
    obtain ⟨b,bS,bE⟩ := ambientSum J x
    have p : s x=b (π x) := bE.self_of_nhds
    have bx : b (π x)≠0 := p ▸ (show 0<s x from X).ne'
    let U := {y : M | b y≠0}
    have Uo : IsOpen U := (isClosed_eq bS.continuous continuous_const).isOpen_compl
    have J : ContMDiffOn STModel 𝓘(ℝ) ∞ (fun y=>a y/b y) U := by
      intro y Y
      have C : ContDiffAt ℝ ∞ (fun r : ℝ=>r⁻¹) (b y) := contDiffAt_id.inv Y
      rw [←contMDiffAt_iff_contDiffAt] at C
      have V : ContMDiffAt STModel 𝓘(ℝ) ∞ (fun y=>(b y)⁻¹) y := C.comp y bS.contMDiffAt
      exact (show ContMDiffAt STModel 𝓘(ℝ) ∞ (fun y=>a y/b y) y from by
        simp only [div_eq_mul_inv]
        exact aS.contMDiffAt.mul V).contMDiffWithinAt
    refine ⟨fun y=>a y/b y,U,Uo,bx,J,?_⟩
    filter_upwards [aE,bE] with y A B
    exact congrArg₂ (·/·) A B

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_separated_compact_weights_have_smooth_representatives_on_actual_open_ambient_rooms
