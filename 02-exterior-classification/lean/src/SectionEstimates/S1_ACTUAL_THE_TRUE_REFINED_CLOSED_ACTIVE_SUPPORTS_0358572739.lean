import TOD4_S1_ACTUAL_FINITE_SMOOTH_ORIGINAL_NATIVE_CUTOFF_COVER_R2
import TOD4_S1_ACTUAL_SUPPORTED_FINITE_SMOOTHING_SAME_STRICT_CONORMAL_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section
variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]

set_option maxHeartbeats 2100000 in
/-- One finite normalized smooth partition on the actual
transverse manifold is paid by its compact retained base,
with the same supported chart rooms. It stays normalized on
an open buffer across the artificial rim. -/
theorem actualS1_true_compact_transverse_base_constructs_one_finite_smooth_partition_of_compact_closed_supports
    (K : Set Q) (Kc : IsCompact K) (U : K→Set Q)
    (Uo : ∀ i,IsOpen (U i)) (iU : ∀ i : K,i.val∈U i) :
    ∃ (J : Finset K) (O : Set Q) (χ : K→Q→ℝ),
      IsOpen O ∧ K⊆O ∧
      (∀ i∈J,ContMDiffOn CutModel RModel ∞ (χ i) O∧tsupport (χ i)⊆U i∧HasCompactSupport (χ i))∧
      ∀ x∈O,(∀ i∈J,0≤χ i x)∧∑ i∈J,χ i x=1 := by
  classical
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace SpaceModel Q
  have localB (i : K) : ∃ b : Q→ℝ,ContMDiff CutModel RModel ∞ b∧tsupport b⊆U i∧HasCompactSupport b∧
      (∀ᶠ y in 𝓝 i.val,b y=1)∧∀ y,b y∈Icc (0:ℝ) 1 := by
    obtain ⟨A,Ac,iA,AU⟩ := exists_compact_subset (Uo i) (iU i)
    obtain ⟨b,bi,b0,bI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior CutModel
      (n:=(⊤ : ENat)) (isClosed_singleton (x:=i.val)) (singleton_subset_iff.mpr iA)
    have C : support (b : Q→ℝ)⊆A := fun y Y=>by
      by_contra H
      exact Y (b0 y H)
    have H : tsupport (b : Q→ℝ)⊆A := closure_minimal C Ac.isClosed
    refine ⟨b,b.contMDiff,H.trans AU,Ac.of_isClosed_subset (isClosed_tsupport _) H,?_ ,bI⟩
    simpa using bi
  choose b bs bU bc bn bi using localB
  let B (i : K) := interior {x : Q|b i x=1}
  have iB (i : K) : i.val∈B i := mem_interior_iff_mem_nhds.mpr (bn i)
  obtain ⟨J,Jc⟩ := Kc.elim_finite_subcover B (fun _=>isOpen_interior)
    (fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,iB ⟨x,X⟩⟩)
  let s : Q→ℝ := fun x=>∑ i∈J,b i x
  have sS : ContMDiff CutModel RModel ∞ s := by
    unfold s
    exact ContMDiff.sum (fun i _=>bs i)
  let O : Set Q := {x | 0<s x}
  have Oo : IsOpen O := isOpen_lt continuous_const sS.continuous
  have KO : K⊆O := by
    intro x X
    obtain ⟨i,Z⟩ := mem_iUnion.mp (Jc X)
    obtain ⟨I,T⟩ := mem_iUnion.mp Z
    have T' : x∈interior {q : Q|b i q=1} := T
    have P : b i x=1 := (show x∈{q : Q|b i q=1} from interior_subset T')
    have L : b i x≤s x := Finset.single_le_sum (fun j _=>(bi j x).1) I
    exact (P.symm ▸ zero_lt_one).trans_le L
  let χ (i : K) := fun x=>b i x/s x
  refine ⟨J,O,χ,Oo,KO,?_,?_⟩
  · intro i _
    have support' : support (χ i)⊆support (b i) := by
      intro x X
      by_contra Y
      have B₀ := notMem_support.mp Y
      apply X
      change b i x/s x=0
      rw [B₀,zero_div]
    have SS : tsupport (χ i)⊆tsupport (b i) := closure_mono support'
    refine ⟨?_,SS.trans (bU i),(bc i).of_isClosed_subset (isClosed_tsupport _) SS⟩
    intro x X
    have Z : 0<s x := X
    have V : ContDiffAt ℝ ∞ (fun t : ℝ=>t⁻¹) (s x) := contDiffAt_id.inv Z.ne'
    rw [←contMDiffAt_iff_contDiffAt] at V
    have W : ContMDiffAt CutModel RModel ∞ (fun y=>(s y)⁻¹) x := V.comp x sS.contMDiffAt
    have k : ContMDiffAt CutModel RModel ∞ (χ i) x := by
      simp only [χ,div_eq_mul_inv]
      exact (bs i).contMDiffAt.mul W
    exact k.contMDiffWithinAt
  · intro x X
    have X' : 0<s x := X
    refine ⟨fun i _=>div_nonneg (bi i x).1 X'.le,?_⟩
    change (∑ i∈J,b i x/s x)=1
    rw [← Finset.sum_div]
    exact div_self X'.ne'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_compact_transverse_base_constructs_one_finite_smooth_partition_of_compact_closed_supports
