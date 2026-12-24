import TOD4_TOD5_S1_ACTUAL_THE_TRUE_QUOTIENT_TRANSITION_IS_A_SMOOTH_FIXED_CLOCK_READ_INSIDE_TWO_LARGER_PRODUCTS_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_TRANSVERSE_SCREENS_GIVE_THE_SAME_SHORT_QUOTIENT_ITS_GENUINE_SMOOTH_LOCAL_ATLAS_R3

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1650000 in
/-- The smooth fixed-clock comparison is the actual transition
between the two open charts of the same genuine short quotient.
Continuity keeps the target coordinate in its own screen; no
global differentiability of the cropped return map is assumed. -/
theorem actualS1_its_true_transverse_chart_change_is_the_smooth_fixed_clock_read_in_the_larger_products
    {X : Type*} [TopologicalSpace X] (τ : X→ℝ)
    (U : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (F G : OpenPartialHomeomorph (ℝ×SpaceModel) X) (N : OpenPartialHomeomorph X SpaceTimeModel)
    (a b : ℝ) (y z : SpaceModel)
    (source : (a,y)∈F.source∧(b,y)∈F.source∧(b,z)∈G.source)
    (join : F (b,y)=G (b,z))
    (nG : F (b,y)∈N.source)
    (FS : ContDiffAt ℝ ∞ (N∘F) (b,y))
    (GS : ContDiffAt ℝ ∞ (G.symm∘N.symm) (N (F (b,y))))
    (Fclk : ∀ q∈F.source,τ (F q)=q.1) (Gclk : ∀ q∈G.source,τ (G q)=q.1)
    (short : b-a∈Icc (-r) r)
    (flow : ∀ᶠ w in 𝓝 y,φ (b-a,F (a,w))=F (b,w)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let P : U→Quotient R := Quotient.mk R
    ∀ (e d : OpenPartialHomeomorph (Quotient R) SpaceModel)
      (F₀ : ∀ w∈e.target,F (a,w)∈U) (G₀ : ∀ w∈d.target,G (b,w)∈U)
      (_eRead : ∀ w (W : w∈e.target),e.symm w=P ⟨F (a,w),F₀ w W⟩)
      (_dRead : ∀ w (W : w∈d.target),d.symm w=P ⟨G (b,w),G₀ w W⟩)
      (_Y : y∈e.target) (_Z : z∈d.target),
      ContDiffAt ℝ ∞ (e.symm.trans d) y := by
  intro R P e d F₀ G₀ eRead dRead Y Z
  let t (w : SpaceModel) := (G.symm (F (b,w))).2
  obtain ⟨TS,EQ⟩ := actualS1_same_short_quotient_transition_is_the_smooth_fixed_clock_read_between_two_true_larger_products
    τ U Uo φ r A F G N a b y z source join (F₀ y Y) (G₀ z Z) nG FS GS Fclk Gclk short flow
  have T₀ : t y=z := by
    change (G.symm (F (b,y))).2=z
    rw [join,G.left_inv source.2.2]
  have T : ∀ᶠ w in 𝓝 y,t w∈d.target := by
    have h : ∀ᶠ w in 𝓝 (t y),w∈d.target := by
      rw [T₀]
      exact d.open_target.mem_nhds Z
    exact TS.continuousAt.tendsto.eventually h
  have equal : (e.symm.trans d)=ᶠ[𝓝 y] t := by
    filter_upwards [EQ,T,e.open_target.eventually_mem Y] with w ⟨u,v,U₀,V₀,E⟩ W H
    have u' : (⟨F (a,w),F₀ w H⟩ : U)=u := Subtype.ext U₀.symm
    have v' : (⟨G (b,t w),G₀ _ W⟩ : U)=v := Subtype.ext V₀.symm
    have r : e.symm w=d.symm (t w) := by rw [eRead w H,dRead _ W,u',v']; exact E
    change d (e.symm w)=t w
    rw [r,d.right_inv W]
  exact TS.congr_of_eventuallyEq equal

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_its_true_transverse_chart_change_is_the_smooth_fixed_clock_read_in_the_larger_products

