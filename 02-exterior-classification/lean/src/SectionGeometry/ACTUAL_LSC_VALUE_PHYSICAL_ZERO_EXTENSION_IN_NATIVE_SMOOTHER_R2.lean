import TOD4_S1_ACTUAL_NATIVE_BOREL_SMOOTHER_ON_COMPACT_CONTROLLED_IVP_ROOM
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification.Tod4
noncomputable section

def actualS1ValueZeroOff {X : Type*} (O : Set X) (h : O→ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x∈O then h ⟨x,hx⟩ else 0

/-- With the true nonnegative path supremum, cutting off by zero
outside its original open domain preserves lower semicontinuity,
even when its limiting boundary values are positive. -/
theorem actualS1_same_nonnegative_path_value_zero_extension_is_lsc
    {X : Type*} [TopologicalSpace X] (O : Set X) (o : IsOpen O)
    (h : O→ℝ) (hs : LowerSemicontinuous h) (h0 : ∀ x,0≤h x) :
    LowerSemicontinuous (actualS1ValueZeroOff O h) := by
  classical
  intro x a A
  by_cases Xo : x∈O
  · let u : O := ⟨x,Xo⟩
    have A' : a<h u := by simpa only [actualS1ValueZeroOff,dite_eq_left Xo,u] using A
    have L : Filter.map ((↑):O→X) (𝓝 u)=𝓝 x := o.isOpenEmbedding_subtypeVal.map_nhds_eq u
    rw [←L]
    change ∀ᶠ y in 𝓝 u,a<actualS1ValueZeroOff O h y.val
    filter_upwards [hs u a A'] with y Y
    simpa only [actualS1ValueZeroOff,dite_eq_left y.property] using Y
  · have la : a<0 := by simpa only [actualS1ValueZeroOff,dite_eq_right Xo] using A
    exact Eventually.of_forall (fun y=>by
      by_cases Y : y∈O
      · simpa only [actualS1ValueZeroOff,dite_eq_left Y] using la.trans_le (h0 ⟨y,Y⟩)
      · simpa only [actualS1ValueZeroOff,dite_eq_right Y] using la)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- One physical LSC function gives a bounded Borel test function
in any actual native chart without assuming any measurability of the
arbitrary values of the chart inverse off its target. -/
theorem actualS1_original_lsc_nonnegative_scalar_has_bounded_native_Borel_test
    (p : M) (h : M→ℝ) (hs : LowerSemicontinuous h) (B : ℝ) (B0 : 0≤B)
    (bounds : ∀ x,0≤h x ∧ h x≤B) :
    let e := extChartAt STModel p
    ∃ f : SpaceTimeModel→ℝ,Measurable f ∧ (∀ y,0≤f y ∧ f y≤B) ∧
      ∀ y∈e.target,f y=h (e.symm y) := by
  classical
  intro e
  let k := fun y : e.target=>h (e.symm y.val)
  have cc : Continuous (fun y : e.target=>e.symm y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt_symm p)
  have ls : LowerSemicontinuous k := fun y a A=>cc.continuousAt.tendsto.eventually (hs (e.symm y.val) a A)
  let f := actualS1ValueZeroOff e.target k
  have fs : LowerSemicontinuous f := actualS1_same_nonnegative_path_value_zero_extension_is_lsc
    e.target (isOpen_extChartAt_target p) k ls (fun y=>(bounds (e.symm y.val)).1)
  refine ⟨f,fs.measurable,?_,?_⟩
  · intro y
    by_cases Y : y∈e.target
    · simpa only [f,k,actualS1ValueZeroOff,dite_eq_left Y] using bounds (e.symm y)
    · simpa only [f,actualS1ValueZeroOff,dite_eq_right Y] using And.intro (le_rfl : (0:ℝ)≤0) B0
  · intro y Y
    simp only [f,actualS1ValueZeroOff,dite_eq_left Y,k]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_nonnegative_path_value_zero_extension_is_lsc
#print axioms EMClassification.Tod4.actualS1_original_lsc_nonnegative_scalar_has_bounded_native_Borel_test
