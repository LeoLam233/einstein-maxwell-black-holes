import TOD4_HORIZONTAL_CONTACT_CONTINUATION
import Mathlib.Topology.Sequences

/-! C30R fixed-filling continuation uses an existential set
of physical graphs; it is not a single global chosen branch.
The same contact scalar is tested on the same compact true
region of each graph in the convergent sequence. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section
variable {B : Type*} [PseudoMetricSpace B] {S : Type*}

theorem actualFilling_exists_on_whole_positive_parameter_interval_from_same_contact_limit
    (δ : ℝ) (δ₁ : δ≤1)
    (P : ℝ→S→Prop) (q : ℝ→S→B→ℝ) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty)
    (openBranch : ∀ s∈Icc δ (1:ℝ),∀ u,P s u→
      ∃ v : ℝ→S,v s=u ∧ (∀ᶠ t in 𝓝 s,P t (v t)) ∧
        ∀ x∈K,ContinuousAt (Function.uncurry (fun t=>q t (v t))) (s,x))
    (compactLimit : ∀ s∈Ico δ (1:ℝ),∀ (t : ℕ→ℝ) (u : ℕ→S),
      Tendsto t atTop (𝓝 s)→
      (∀ n,t n∈Icc δ (1:ℝ) ∧ P (t n) (u n) ∧ ∀ x∈K,0<q (t n) (u n) x)→
      ∃ (r : ℕ→ℕ) (v : S),StrictMono r ∧ P s v ∧
        ∀ x∈K,Tendsto (fun n=>q (t (r n)) (u (r n)) x) atTop (𝓝 (q s v x)))
    (contact : ∀ s∈Ico δ (1:ℝ),∀ v,P s v→(∀ x∈K,0≤q s v x)→∀ x∈K,0<q s v x)
    (start : ∃ u,P 1 u ∧ ∀ x∈K,0<q 1 u x) :
    ∀ s∈Icc δ (1:ℝ),∃ v,P s v ∧ ∀ x∈K,0<q s v x := by
  let good := fun s : ℝ=>∃ u,P s u ∧ ∀ x∈K,0<q s u x
  let E : Set (Icc δ (1:ℝ)) := {t|good t.val}
  have O (s : ℝ) (hs : s∈Icc δ (1:ℝ)) (h : good s) : ∀ᶠ t in 𝓝 s,good t := by
    obtain ⟨u,Pu,Q⟩ := h
    obtain ⟨v,v₀,V,C⟩ := openBranch s hs u Pu
    obtain ⟨r,r₀,c,c₀,A⟩ :=
      positiveOnCompact_uniform_near (fun t=>q t (v t)) s K Kc Kn C (by simpa only [v₀] using Q)
    filter_upwards [V,ball_mem_nhds s r₀] with t V' T
    exact ⟨v t,V',fun x X=>c₀.trans_le (A t (mem_ball.mp T) x X)⟩
  have eO : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t T
    exact continuous_subtype_val.continuousAt.tendsto.eventually (O t.val t.property T)
  have eC : IsClosed E := by
    apply isClosed_of_closure_subset
    intro t T
    by_cases st : t.val=1
    · change good t.val; rw [st]; exact start
    have tI : t.val∈Ico δ (1:ℝ) := ⟨t.property.1,lt_of_le_of_ne t.property.2 st⟩
    obtain ⟨v,hV,V⟩ := mem_closure_iff_seq_limit.mp T
    have W : ∀ n,good (v n).val := hV
    choose u Pu Qu using W
    have R := compactLimit t.val tI (fun n=>(v n).val) u
      (continuous_subtype_val.continuousAt.tendsto.comp V)
      (fun n=>⟨(v n).property,Pu n,Qu n⟩)
    obtain ⟨r,z,_,Z,L⟩ := R
    exact ⟨z,Z,contact t.val tI z Z (fun x X=>ge_of_tendsto (L x X)
      (Eventually.of_forall (fun n=>(Qu (r n) x X).le)))⟩
  let _ : PreconnectedSpace (Icc δ (1:ℝ)) := Subtype.preconnectedSpace isPreconnected_Icc
  let e₁ : Icc δ (1:ℝ) := ⟨1,δ₁,le_rfl⟩
  have all : E=univ := (show IsClopen E from ⟨eC,eO⟩).eq_univ ⟨e₁,start⟩
  intro s S'
  have z : (⟨s,S'⟩ : Icc δ (1:ℝ))∈E := by rw [all]; exact mem_univ _
  exact z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_exists_on_whole_positive_parameter_interval_from_same_contact_limit
