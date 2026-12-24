import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_ALL_TIMES

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The original cofinal matches define the same continuous
two-sided evolution on the compact tail. No external global
geodesic flow is used. -/
theorem horizon_actual_cofinal_shift_flow (c : ℝ → Y)
    (hAll : ∀ x ∈ horizonActualOneSidedPhaseTail c, ∀ s : ℝ,
      ∃ y, HorizonActualCofinalShift c s x y) :
    ∃ φ : StationaryFlow (horizonActualOneSidedPhaseTail c),
      (∀ s, Continuous (φ.eval s)) ∧
      ∀ s x, HorizonActualCofinalShift c s x.val (φ.eval s x).val := by
  let A := horizonActualOneSidedPhaseTail c
  let pick : ℝ → A → Y := fun s x => Classical.choose (hAll x.val x.property s)
  have hp (s : ℝ) (x : A) : HorizonActualCofinalShift c s x.val (pick s x) :=
    Classical.choose_spec (hAll x.val x.property s)
  let P : ℝ → A → A := fun s x => ⟨pick s x,(hp s x).maps_tail x.property⟩
  let φ : StationaryFlow A :=
    ⟨P,fun x => Subtype.ext ((hp 0 x).unique x.property (HorizonActualCofinalShift.zero c x.val)),
      fun r s x => Subtype.ext ((hp (r+s) x).unique x.property
        (by simpa only [add_comm r s] using (hp s x).add (hp r (P s x))))⟩
  refine ⟨φ,?_ ,hp⟩
  intro s
  have hC : Continuous (fun x => pick s x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨Q,U,_hQ,hU,hxU,hQc,a,hMatch⟩ := hp s x
    have hAt : ContinuousAt (fun w : A => Q w.val) x :=
      (hQc.continuousAt (hU.mem_nhds hxU)).comp continuous_subtype_val.continuousAt
    have hSame : ∀ᶠ w : A in 𝓝 x, Q w.val = pick s w := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU.mem_nhds hxU)] with w hw
      exact HorizonActualCofinalShift.unique w.property
        ⟨Q,U,rfl,hU,hw,hQc,a,hMatch⟩ (hp s w)
    exact hAt.congr hSame
  exact hC.subtype_mk _

end
end EMClassification
#print axioms EMClassification.horizon_actual_cofinal_shift_flow
