import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_BASE_PAYS_ONE_COMPACT_CUTOFF_WITH_BOTH_ORIGINAL_CONSTANT_GERMS
import TOD4_TOD5_S1_ACTUAL_THE_CONSTRUCTED_COMPACT_WEAK_GRAPH_READS_BOTH_ITS_REAL_CLOCKS_AS_SINGLE_CONTINUOUS_HEIGHT_SCALARS_R4

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section

set_option maxHeartbeats 12500000 in
/-- A genuine smooth transverse height on an open working room
becomes a single continuous height on the closed visible
base, with exactly the same open germs throughout the compact
target. Only the new smooth function is cut off. The old weak
height is never evaluated at a point of an invisible closed gap. -/
theorem actualS1_the_real_smooth_height_keeps_its_exact_germ_after_extension_on_the_closed_visible_base
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (Y K O : Set Q) (Oo : IsOpen O) (KO : K⊆O)
    (old : Y→ℝ) (oldC : Continuous old) (s : O→ℝ) (sC : Continuous s)
    (χ : O→ℝ) (χC : Continuous χ) (χK : HasCompactSupport χ)
    (one : ∀ y : O,y.val∈K→χ=ᶠ[𝓝 y](fun _=>1)) :
    ∃ h : Y→ℝ,Continuous h ∧ (∀ y : Y,y.val∉O→h y=old y) ∧
      (∀ y : Y,y.val∈K→
        ∀ᶠ v in 𝓝 y,∃ V : v.val∈O,h v=s ⟨v.val,V⟩) ∧
      ∀ y : Y,∀ OY : y.val∈O,
        h y=old y+χ ⟨y.val,OY⟩*(s ⟨y.val,OY⟩-old y) := by
  classical
  let A := (Subtype.val : O→Q) '' tsupport χ
  have AC : IsCompact A := χK.image continuous_subtype_val
  have AO : A⊆O := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have AO' : IsOpen Aᶜ := AC.isClosed.isOpen_compl
  let h (y : Y) : ℝ :=
    if Z : y.val∈O then old y+χ ⟨y.val,Z⟩*(s ⟨y.val,Z⟩-old y) else old y
  have read (y : Y) (Z : y.val∈O) :
      h y=old y+χ ⟨y.val,Z⟩*(s ⟨y.val,Z⟩-old y) := dite_eq_left Z
  have oldRead (y : Y) (hy : y.val∉A) : h y=old y := by
    by_cases Z : y.val∈O
    · have no : (⟨y.val,Z⟩ : O)∉support χ :=
        fun T=>hy ⟨⟨y.val,Z⟩,subset_closure T,rfl⟩
      rw [read y Z,notMem_support.mp no,zero_mul,add_zero]
    · exact dite_eq_right Z
  let U : Set Y := (Subtype.val : Y→Q) ⁻¹' O
  have Uo : IsOpen U := Oo.preimage continuous_subtype_val
  let j (y : U) : O := ⟨y.val.val,y.property⟩
  have jC : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let ambient (y : U) : ℝ :=
    old y.val+χ (j y)*(s (j y)-old y.val)
  have c : Continuous ambient :=
    (oldC.comp continuous_subtype_val).add
      ((χC.comp jC).mul ((sC.comp jC).sub (oldC.comp continuous_subtype_val)))
  have e : ContinuousOn h U := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun y : U=>h y.val)
    have E : (fun y : U=>h y.val)=ambient := funext (fun y=>read y.val y.property)
    rwa [E]
  have hC : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases Z : y.val∈O
    · exact e.continuousAt (Uo.mem_nhds Z)
    · have Y0 : y.val∉A := fun yA=>Z (AO yA)
      apply oldC.continuousAt.congr
      filter_upwards [continuous_subtype_val.continuousAt.tendsto (AO'.mem_nhds Y0)] with w W
      exact (oldRead w W).symm
  refine ⟨h,hC,fun y Z=>dite_eq_right Z,?_,read⟩
  intro y YK
  let y' : U := ⟨y,KO YK⟩
  have A1 := jC.continuousAt.tendsto.eventually (one (j y') YK)
  have A2 : ∀ᶠ v in 𝓝 y',h v.val=s (j v) := by
    filter_upwards [A1] with v V
    rw [read v.val v.property]
    change χ (j v)=1 at V
    change old v.val+χ (j v)*(s (j v)-old v.val)=s (j v)
    rw [V,one_mul]
    ring
  obtain ⟨N,Nsub,No,IN⟩ := mem_nhds_iff.mp A2
  have M : IsOpen ((Subtype.val : U→Y) '' N) := Uo.isOpenMap_subtype_val N No
  filter_upwards [M.eventually_mem (mem_image_of_mem (Subtype.val : U→Y) IN)] with v V
  obtain ⟨w,W,rfl⟩ := V
  exact ⟨w.property,Nsub W⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_real_smooth_height_keeps_its_exact_germ_after_extension_on_the_closed_visible_base
