import TOD4_S1_ACTUAL_SMOOTH_CUTOFF_OBSERVATION_PHYSICAL_JETS_R4
import TOD4_S1_ACTUAL_ROUGH_LIMIT_FUTURE_CAUSAL_DERIVATIVE_RECHART

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1CutoffOfPhysicalConstantObserver (p : M) (χ : M→ℝ) (v : SpaceTimeModel)
    (x : M) : TVec x := χ x • chartBackward p x v

set_option maxHeartbeats 1250000 in
/-- A compactly supported multiple of a written constant vector is
a true smooth physical section in every native chart including
outside its support. The chart read of its tangent uses precisely
the same true mfderiv coordinate transformation. -/
theorem ClassificationInput.actualS1_same_supported_chart_observer_has_all_native_smooth_reads
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (χ : M→ℝ) (v : SpaceTimeModel)
    (C : ContMDiff STModel 𝓘(ℝ) ∞ χ) (T : tsupport χ⊆(extChartAt STModel p).source)
    (q : M) (x : SpaceTimeModel) (X : x∈(extChartAt STModel q).target) :
    ContDiffAt ℝ ∞ (writtenTime (actualS1CutoffOfPhysicalConstantObserver p χ v) q) x := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let y := f.symm x
  have YY : y∈f.source := f.map_target X
  have XC : ContinuousAt f.symm x := (continuousOn_extChartAt_symm q).continuousAt (isOpen_extChartAt_target q |>.mem_nhds X)
  have χS : ContDiffOn ℝ ∞ (χ∘f.symm) f.target :=
    contMDiffOn_iff_contDiffOn.mp (C.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))
  by_cases Y : y∈e.source
  · let r := H.rechart p q
    let s := H.rechart q p
    have E₀ : s x=e y := by
      have Q := H.rechart_val YY p
      change H.rechart q p (f (f.symm x))=e y at Q
      rwa [f.right_inv X] at Q
    have t₀ : s x∈e.target := E₀.symm ▸ e.map_source Y
    have t₁ : e.symm (s x)∈f.source := by rw [E₀,e.left_inv Y]; exact YY
    have rS := H.actual_rechart_smooth_on_original_overlap p q t₀ t₁
    have sS := H.actual_rechart_smooth_on_original_overlap q p X Y
    have rP : ContDiffAt ℝ ∞ (fun z=>fderiv ℝ r z v) (s x) :=
      (rS.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have G : ContDiffAt ℝ ∞ (fun z=>χ (f.symm z) • fderiv ℝ r (s z) v) x :=
      (χS.contDiffAt ((isOpen_extChartAt_target q).mem_nhds X)).smul (rP.comp x sS)
    apply G.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds X,XC.eventually ((isOpen_extChartAt_source p).mem_nhds Y)]
      with z Z P
    let w := f.symm z
    have Q : w∈f.source := f.map_target Z
    have W := H.rechart_deriv P Q (chartBackward p w v)
    have D : fderiv ℝ r (s z) v=chartForward q w (chartBackward p w v) := by
      have U := chartForward_backward p w P v
      have E : s z=e w := by
        have EQ := H.rechart_val Q p
        change H.rechart q p (f (f.symm z))=e w at EQ
        rwa [f.right_inv Z] at EQ
      change fderiv ℝ r (e w) (chartForward p w (chartBackward p w v))=_ at W
      rw [U,←E] at W
      exact W
    change chartForward q w (χ w • chartBackward p w v)=χ w • fderiv ℝ r (s z) v
    rw [map_smul,D]
  · have no : y∉tsupport χ := fun Y=>‹y∉e.source› (T Y)
    have G : ContDiffAt ℝ ∞ (fun _ : SpaceTimeModel=>(0:SpaceTimeModel)) x := contDiffAt_const
    apply G.congr_of_eventuallyEq
    filter_upwards [XC.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds no)] with z Z
    have zχ : χ (f.symm z)=0 := notMem_support.mp (fun A=>Z (subset_tsupport _ A))
    change chartForward q (f.symm z) (χ (f.symm z) • chartBackward p (f.symm z) v)=0
    rw [zχ,zero_smul,map_zero]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_supported_chart_observer_has_all_native_smooth_reads

