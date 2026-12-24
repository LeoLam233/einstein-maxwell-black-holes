import integration_tod3.PairedFluxActualPhysicalBookSwitch
import integration_tod3.SpinActualMarkedDiracSmooth
import integration_tod3.SpinActualMarkedHilbertWriteMeasurable

/-! The exact selected-branch divergence is Borel on its physical
atlas. It need not be continuous at an interior max interface.
The original-half observable can be zero-extended measurably,
without any geometric field extension across the doubled seam. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000

theorem actual_native_switch_intrinsic_on_true_target_is_measurable
    (h : SpatialCov2) (O : Set SpaceModel) (Oo : IsOpen O)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (hd : ∀ y∈O,(h y).det≠0)
    (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (as : ContDiffOn ℝ ∞ a O) (bs : ContDiffOn ℝ ∞ b O)
    (Es : ∀ k,ContDiffOn ℝ ∞ (fun y=>E y k) O)
    (Js : ∀ k,ContDiffOn ℝ ∞ (fun y=>J y k) O) :
    Measurable (fun y : O=>actualNativeSwitchIntrinsicDensity h a b E J y.val) := by
  classical
  have sc (f : SpaceModel→ℝ) (F : ContDiffOn ℝ ∞ f O) :
      Continuous (fun y : O=>f y.val) := continuousOn_iff_continuous_domRestrict.mp F.continuousOn
  have dc (f : SpaceModel→ℝ) (F : ContDiffOn ℝ ∞ f O) (i : Ix3) :
      Continuous (fun y : O=>normCutSpatialPartial f y.val i) :=
    sc _ (((F.fderiv_of_isOpen Oo (by simp : ∞+1≤∞)).clm_apply contDiffOn_const))
  have G (i j : Ix3) :
      Continuous (fun y : O=>normCutIntrinsicGamma h y.val (endUnitAxis i) (endUnitAxis j) i) :=
    sc _ (actual_native_spin_christoffel_smooth_on_det O Oo h hs hd i i j)
  let A := fun y : O=>a y.val
  let B := fun y : O=>b y.val
  let T := {y : O | B y≤A y}
  have Tc : MeasurableSet T := measurableSet_le (sc b bs).measurable (sc a as).measurable
  have d (i : Ix3) : Measurable (fun y : O=>actualNativeSwitchScalar a b y.val i) := by
    change Measurable (T.piecewise (fun y : O=>normCutSpatialPartial a y.val i)
      (fun y : O=>normCutSpatialPartial b y.val i))
    exact (dc a as i).measurable.piecewise Tc (dc b bs i).measurable
  have div (X : SpaceModel→Tangent) (XS : ∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) O) :
      Continuous (fun y : O=>actualHorizontalIntrinsicDivergence h X y.val) := by
    unfold actualHorizontalIntrinsicDivergence
    exact continuous_finsetSum _ (fun i _=>(dc (fun y=>X y i) (XS i) i).add
      (continuous_finsetSum _ (fun j _=>(G i j).mul (sc _ (XS j)))))
  have pair : Measurable (fun y : O=>dot (actualNativeSwitchScalar a b y.val) (E y.val)) := by
    simp only [actual_native_spin_dot_as_sum]
    exact Finset.measurable_sum _ (fun i _=>(d i).mul (sc _ (Es i)).measurable)
  exact (pair.add (((sc a as).max (sc b bs)).measurable.mul (div E Es).measurable)).add (div J Js).measurable

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

theorem ActualWrittenSwitchedField.actual_readIntrinsic_is_same_physical_Borel (W : ActualWrittenSwitchedField A) :
    Measurable W.readIntrinsic := by
  obtain ⟨B⟩ := A.actual_spin_borel_partition_nonempty
  have covers (x : M) : ∃ n,x∈B.piece n := by
    have X : x∈⋃ n,B.piece n := B.cover.symm ▸ mem_univ x
    exact mem_iUnion.mp X
  apply actual_measurable_from_countable_restrictions B.piece B.measurablePiece covers
  intro n
  let p := B.p n
  let e := A.chart p
  let g (x : B.piece n) : e.target := ⟨e x.val,e.map_source (B.inside n x.property)⟩
  have gc : Continuous g := ((continuousOn_iff_continuous_domRestrict.mp
    (e.continuousOn.mono (B.inside n))).subtype_mk _)
  have D := actual_native_switch_intrinsic_on_true_target_is_measurable (A.metric p) e.target e.open_target
    (A.metricSmooth p) (fun y hy=>(A.metricPositive p y hy).ne')
    (W.left p) (W.right p) (W.E p) (W.J p) (W.smoothLeft p) (W.smoothRight p) (W.smoothE p) (W.smoothJ p)
  have eq : (fun x : B.piece n=>W.readIntrinsic x.val)=
      (fun y : e.target=>actualNativeSwitchIntrinsicDensity (A.metric p)
        (W.left p) (W.right p) (W.E p) (W.J p) y.val) ∘ g := by
    funext x
    exact W.actual_same_intrinsic_scalar x.val p x.val ⟨A.memSource x.val,B.inside n x.property⟩
  rw [eq]
  exact D.comp gc.measurable

omit [MeasurableSpace M] [Nonempty M] [SecondCountableTopology M] [BorelSpace M] in
def actualOriginalHalfScalarZeroExtension (W : Set M) (f : W→ℝ) : M→ℝ := by
  classical
  exact fun x=>if hx : x∈W then f ⟨x,hx⟩ else 0

omit [TopologicalSpace M] [Nonempty M] [SecondCountableTopology M] [BorelSpace M] in
theorem actual_original_half_scalar_zero_extension_measurable
    (W : Set M) (Wm : MeasurableSet W) (f : W→ℝ) (F : Measurable f) :
    Measurable (actualOriginalHalfScalarZeroExtension W f) := by
  classical
  unfold actualOriginalHalfScalarZeroExtension
  intro s sm
  let R : Set M := (Subtype.val : W→M) '' (f ⁻¹' s)
  have M' : MeasurableSet R :=
    ((MeasurableEmbedding.subtype_coe Wm).measurableSet_image).mpr (F sm)
  by_cases h0 : (0:ℝ)∈s
  · have eq : (fun x=>if hx : x∈W then f ⟨x,hx⟩ else 0) ⁻¹' s=R∪Wᶜ := by
      ext x
      by_cases hx : x∈W
      · simp only [mem_preimage,mem_union,mem_compl_iff,hx,not_true_eq_false,or_false]
        constructor
        · intro v
          exact ⟨⟨x,hx⟩,v,rfl⟩
        · rintro ⟨y,h,rfl⟩
          exact h
      · simp [hx,h0]
    rw [eq]
    exact M'.union Wm.compl
  · have eq : (fun x=>if hx : x∈W then f ⟨x,hx⟩ else 0) ⁻¹' s=R := by
      ext x
      by_cases hx : x∈W
      · simp only [mem_preimage,dite_eq_left hx]
        constructor
        · intro v
          exact ⟨⟨x,hx⟩,v,rfl⟩
        · rintro ⟨y,h,rfl⟩
          exact h
      · have R0 : x∉R := fun ⟨y,_,hy⟩=>hx (hy ▸ y.property)
        simp [hx,h0,R0]
    rw [eq]
    exact M'

#print axioms actual_native_switch_intrinsic_on_true_target_is_measurable
#print axioms ActualWrittenSwitchedField.actual_readIntrinsic_is_same_physical_Borel
#print axioms actual_original_half_scalar_zero_extension_measurable
end
end EMClassification.Tod3.SwitchedFlux