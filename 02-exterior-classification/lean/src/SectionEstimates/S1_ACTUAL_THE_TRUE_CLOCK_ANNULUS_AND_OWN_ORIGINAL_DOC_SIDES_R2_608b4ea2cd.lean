import TOD4_TOD5_S1_ACTUAL_THE_RELATIVE_DOC_BAND_FRONTIER_IS_ONLY_THE_TRUE_TRANSVERSE_RIM_OR_CLOCK_ANNULUS_R3
import TOD4_TOD5_S1_ACTUAL_REAL_OLD_AND_NEW_PHYSICAL_CLOCKS_GLUE_ONE_ACAUSAL_RELATIVELY_CLOSED_INTERFACE_IN_THE_ORIGINAL_DOC

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

set_option maxHeartbeats 4400000 in
/-- Check original side agreement at the two actual sorts of
frontier of the cut band. At a time annulus the quantitative
height error pays the sign. At an artificial transverse rim,
the two genuine clocks have the same strict sign in the actual
DOC, or the retained outer annulus is exactly unchanged. -/
theorem actualS1_true_time_annulus_and_transverse_rim_prices_pay_original_side_agreement_near_the_whole_band_frontier
    {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (R : Set D) (Ro : IsOpen R) (b : D→Y) (bC : ContinuousOn b R)
    (V : Set Y) (Vo : IsOpen V) (ρ : ℝ) (ρ₀ : 0<ρ) (o n : D→ℝ)
    (oC : ContinuousOn o R) (nC : ContinuousOn n R) (P F : Set D) :
    let W : Set D := R∩b⁻¹' V∩{x | |o x|<ρ}
    closure W⊆R → (∀ x∈W,(o x<0↔x∈P)∧(0<o x↔x∈F)) →
    (∀ x∈closure W,|n x-o x|≤ρ/3) →
    (∀ x∈closure W,b x∈frontier V→
      (o x<0∧n x<0)∨(0<o x∧0<n x)∨n=ᶠ[𝓝 x]o) →
    IsOpen W∧∀ x∈frontier W,∀ᶠ y in 𝓝 x,y∈W→
      (n y<0↔y∈P)∧(0<n y↔y∈F) := by
  intro W WR old near rim
  obtain ⟨Wo,FR⟩ := actualS1_true_relative_band_frontier_has_only_its_transverse_rim_or_same_clock_edge
    R Ro b bC o oC V Vo ρ WR
  refine ⟨Wo,?_⟩
  intro x X
  have XC : x∈closure W := frontier_subset_closure X
  have XR : x∈R := WR XC
  have O := (oC x XR).continuousAt (Ro.mem_nhds XR)
  have N := (nC x XR).continuousAt (Ro.mem_nhds XR)
  have lt (ox : o x<0) (nx : n x<0) : ∀ᶠ y in 𝓝 x,y∈W→
      (n y<0↔y∈P)∧(0<n y↔y∈F) := by
    filter_upwards [O.tendsto (Iio_mem_nhds ox),N.tendsto (Iio_mem_nhds nx)] with y OY NY
    intro Y
    exact ⟨(iff_of_true NY OY).trans (old y Y).1,
      (iff_of_false NY.not_gt OY.not_gt).trans (old y Y).2⟩
  have gt (ox : 0<o x) (nx : 0<n x) : ∀ᶠ y in 𝓝 x,y∈W→
      (n y<0↔y∈P)∧(0<n y↔y∈F) := by
    filter_upwards [O.tendsto (Ioi_mem_nhds ox),N.tendsto (Ioi_mem_nhds nx)] with y OY NY
    intro Y
    exact ⟨(iff_of_false NY.not_gt OY.not_gt).trans (old y Y).1,
      (iff_of_true NY OY).trans (old y Y).2⟩
  rcases (FR x X).2.2 with rimX|time
  · rcases rim x XC rimX with ⟨oX,nX⟩|⟨oX,nX⟩|E
    · exact lt oX nX
    · exact gt oX nX
    · filter_upwards [E] with y Y
      intro WY
      rw [show n y=o y from Y]
      exact old y WY
  · have E := abs_le.mp (near x XC)
    rcases le_total (o x) 0 with L|L
    · rw [abs_of_nonpos L] at time
      exact lt (by linarith only [time,ρ₀]) (by linarith only [time,E.2,ρ₀])
    · rw [abs_of_nonneg L] at time
      exact gt (by linarith only [time,ρ₀]) (by linarith only [time,E.1,ρ₀])

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4300000 in
/-- The actual temporal band, its closed-copy buffer and the
two real rim tests glue the final physical crossing clocks
with the unchanged original clocks. The resulting interface
belongs to the same original acausal DOC. -/
theorem _root_.EMClassification.ClassificationInput.actualS1_the_real_final_band_and_its_two_native_frontier_checks_glue_the_acausal_original_interface
    (H : ClassificationInput (M:=M) (S:=S)) {Y : Type*} [TopologicalSpace Y]
    (R : Set H.outside) (Ro : IsOpen R) (b : H.outside→Y) (bC : ContinuousOn b R)
    (V : Set Y) (Vo : IsOpen V) (ρ : ℝ) (ρ₀ : 0<ρ) (o n : H.outside→ℝ)
    (oC : ContinuousOn o R) (nC : ContinuousOn n R) (P F : Set H.outside)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F)
    (old : ∀ x∈(P∪F)ᶜ,ActualS1LocalPhysicalSideClock H P F x) :
    let W : Set H.outside := R∩b⁻¹' V∩{x | |o x|<ρ}
    closure W⊆R → (∀ x∈W,(o x<0↔x∈P)∧(0<o x↔x∈F)) →
    (∀ x∈closure W,|n x-o x|≤ρ/3) →
    (∀ x∈closure W,b x∈frontier V→
      (o x<0∧n x<0)∨(0<o x∧0<n x)∨n=ᶠ[𝓝 x]o) →
    (∀ x∈W,n x=0→ActualS1LocalPhysicalSideClock H (W∩{y|n y<0}) (W∩{y|0<n y}) x) →
    ∃ (U P' F' G : Set H.outside),IsOpen U∧IsOpen P'∧IsOpen F'∧IsClosed G∧
      Disjoint P' F'∧G=(P'∪F')ᶜ∧P'∪F'∪G=univ∧
      (∀ x∈W,(x∈P'↔n x<0)∧(x∈F'↔0<n x)∧(x∈G↔n x=0))∧
      (∀ x∈U,(x∈P'↔x∈P)∧(x∈F'↔x∈F)∧(x∈G↔x∉P∧x∉F))∧
      (∀ x∈G,ActualS1LocalPhysicalSideClock H P' F' x)∧
      ∀ x y : H.outside,x∈G→y∈G→CausalIn H.g H.timeDirection H.outside x y→x=y := by
  intro W WR sides err rim new
  obtain ⟨Wo,near⟩ := actualS1_true_time_annulus_and_transverse_rim_prices_pay_original_side_agreement_near_the_whole_band_frontier
    R Ro b bC V Vo ρ ρ₀ o n oC nC P F WR sides err rim
  exact H.actualS1_real_old_and_new_physical_clocks_glue_an_acausal_relatively_closed_interface_on_the_formal_DOC
    W P F n Wo Po Fo PF (nC.mono (fun _ X=>X.1.1)) near old new

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_time_annulus_and_transverse_rim_prices_pay_original_side_agreement_near_the_whole_band_frontier
#print axioms EMClassification.ClassificationInput.actualS1_the_real_final_band_and_its_two_native_frontier_checks_glue_the_acausal_original_interface
