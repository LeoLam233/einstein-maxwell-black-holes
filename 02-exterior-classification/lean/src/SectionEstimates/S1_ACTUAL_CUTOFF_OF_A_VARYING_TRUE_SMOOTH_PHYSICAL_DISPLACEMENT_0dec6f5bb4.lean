import TOD4_S1_ACTUAL_CUTOFF_OF_ONE_TRUE_PHYSICAL_CONSTANT_OBSERVER_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1CutoffOfNativeDisplacement (p : M) (χ : M→ℝ) (v : SpaceTimeModel→SpaceTimeModel)
    (x : M) : TVec x := χ x • chartBackward p x (v (extChartAt STModel p x))

set_option maxHeartbeats 1600000 in
/-- The actual varying local logarithm can be cut off inside its
true native room and is a genuine smooth physical displacement
in every receiving chart, also across the edge of its support. -/
theorem ClassificationInput.actualS1_supported_varying_native_log_is_smooth_in_every_physical_chart
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (χ : M→ℝ) (v : SpaceTimeModel→SpaceTimeModel)
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (VS : ContDiffOn ℝ ∞ v U)
    (C : ContMDiff STModel 𝓘(ℝ) ∞ χ)
    (T : tsupport χ⊆(extChartAt STModel p).source∩(extChartAt STModel p) ⁻¹' U)
    (q : M) (x : SpaceTimeModel) (X : x∈(extChartAt STModel q).target) :
    ContDiffAt ℝ ∞ (writtenTime (actualS1CutoffOfNativeDisplacement p χ v) q) x := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let y := f.symm x
  have YY : y∈f.source := f.map_target X
  have XC : ContinuousAt f.symm x :=
    (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds X)
  have χS : ContDiffOn ℝ ∞ (χ∘f.symm) f.target :=
    contMDiffOn_iff_contDiffOn.mp (C.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))
  by_cases Y : y∈e.source∩e ⁻¹' U
  · let r := H.rechart p q
    let s := H.rechart q p
    have E₀ : s x=e y := by
      have Q := H.rechart_val YY p
      change H.rechart q p (f (f.symm x))=e y at Q
      rwa [f.right_inv X] at Q
    have t₀ : s x∈e.target := E₀.symm ▸ e.map_source Y.1
    have t₁ : e.symm (s x)∈f.source := by rw [E₀,e.left_inv Y.1]; exact YY
    have tU : s x∈U := by rw [E₀]; exact Y.2
    have rS := H.actual_rechart_smooth_on_original_overlap p q t₀ t₁
    have sS := H.actual_rechart_smooth_on_original_overlap q p X Y.1
    have rP : ContDiffAt ℝ ∞ (fun z=>fderiv ℝ r z (v z)) (s x) :=
      (rS.fderiv_right (m:=∞) (by simp)).clm_apply (VS.contDiffAt (Uo.mem_nhds tU))
    have G : ContDiffAt ℝ ∞ (fun z=>χ (f.symm z) • fderiv ℝ r (s z) (v (s z))) x :=
      (χS.contDiffAt ((isOpen_extChartAt_target q).mem_nhds X)).smul (rP.comp x sS)
    apply G.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds X,
      XC.eventually ((isOpen_extChartAt_source p).mem_nhds Y.1)] with z Z P
    let w := f.symm z
    have Q : w∈f.source := f.map_target Z
    have W := H.rechart_deriv P Q (chartBackward p w (v (e w)))
    have E : s z=e w := by
      have EQ := H.rechart_val Q p
      change H.rechart q p (f (f.symm z))=e w at EQ
      rwa [f.right_inv Z] at EQ
    have D : fderiv ℝ r (s z) (v (s z))=chartForward q w (chartBackward p w (v (e w))) := by
      have A := chartForward_backward p w P (v (e w))
      change fderiv ℝ r (e w) (chartForward p w (chartBackward p w (v (e w))))=_ at W
      rw [A,←E] at W
      simpa only [E] using W
    change chartForward q w (χ w • chartBackward p w (v (e w)))=χ w • fderiv ℝ r (s z) (v (s z))
    rw [map_smul,D]
  · have no : y∉tsupport χ := fun Y'=>Y (T Y')
    have G : ContDiffAt ℝ ∞ (fun _ : SpaceTimeModel=>(0:SpaceTimeModel)) x := contDiffAt_const
    apply G.congr_of_eventuallyEq
    filter_upwards [XC.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds no)] with z Z
    have zχ : χ (f.symm z)=0 := notMem_support.mp (fun A=>Z (subset_tsupport _ A))
    change chartForward q (f.symm z) (χ (f.symm z) • chartBackward p (f.symm z) (v (e (f.symm z))))=0
    rw [zχ,zero_smul,map_zero]

/-- A finite physical cutoff sum of true local logarithms stays
smooth, and on the original copied closed side it is precisely the
one original logarithm if each active cut-off reads it. -/
theorem ClassificationInput.actualS1_finite_varying_native_logs_glue_one_smooth_displacement_with_exact_closed_value
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*} (J : Finset I)
    (p : I→M) (χ : I→M→ℝ) (v : I→SpaceTimeModel→SpaceTimeModel) (U : I→Set SpaceTimeModel)
    (Uo : ∀ i∈J,IsOpen (U i)) (VS : ∀ i∈J,ContDiffOn ℝ ∞ (v i) (U i))
    (CS : ∀ i∈J,ContMDiff STModel 𝓘(ℝ) ∞ (χ i))
    (sup : ∀ i∈J,tsupport (χ i)⊆(extChartAt STModel (p i)).source∩(extChartAt STModel (p i)) ⁻¹' U i)
    (K : Set M) (v₀ : (x : M)→TVec x)
    (mass : ∀ x∈K,∑ i∈J,χ i x=1)
    (agree : ∀ x∈K,∀ i∈J,χ i x≠0→chartBackward (p i) x (v i (extChartAt STModel (p i) x))=v₀ x) :
    let V := fun x=>∑ i∈J,actualS1CutoffOfNativeDisplacement (p i) (χ i) (v i) x
    (∀ q z,z∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) z) ∧
    ∀ x∈K,V x=v₀ x := by
  classical
  intro V
  constructor
  · intro q z Z
    have E : writtenTime V q=(fun y=>∑ i∈J,writtenTime (actualS1CutoffOfNativeDisplacement (p i) (χ i) (v i)) q y) := by
      funext y
      change chartForward q ((extChartAt STModel q).symm y) (∑ i∈J,
        actualS1CutoffOfNativeDisplacement (p i) (χ i) (v i) ((extChartAt STModel q).symm y))=_
      simp only [map_sum]; rfl
    rw [E]
    exact ContDiffAt.sum (fun i I=>H.actualS1_supported_varying_native_log_is_smooth_in_every_physical_chart
      (p i) (χ i) (v i) (U i) (Uo i I) (VS i I) (CS i I) (sup i I) q z Z)
  · intro x X
    change (∑ i∈J,χ i x • chartBackward (p i) x (v i (extChartAt STModel (p i) x)))=v₀ x
    calc
      _=(∑ i∈J,χ i x•v₀ x) := by
        apply Finset.sum_congr rfl
        intro i I
        by_cases Z : χ i x=0
        · rw [Z,zero_smul,zero_smul]
        · rw [agree x X i I Z]
      _=(∑ i∈J,χ i x)•v₀ x := by rw [Finset.sum_smul]
      _=v₀ x := by rw [mass x X,one_smul]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_supported_varying_native_log_is_smooth_in_every_physical_chart
#print axioms EMClassification.ClassificationInput.actualS1_finite_varying_native_logs_glue_one_smooth_displacement_with_exact_closed_value
