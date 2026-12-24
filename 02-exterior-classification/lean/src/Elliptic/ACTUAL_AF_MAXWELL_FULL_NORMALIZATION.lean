import TOD4_ACTUAL_AF_ORIGINAL_CONTRACTION_BOUND_R3
import TOD4_ACTUAL_AF_POTENTIAL_NORMALIZATION_R2

/-! The §5 electric/magnetic primitive constants are fixed by
the same physical asymptotic end. The only input still isolated
here is boundedness of the true original stationary Killing
components, supplied by the actual §2 KID normalization. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalMaxwell_normalized_from_same_Killing
    (H : ClassificationInput (M:=M) (S:=S)) (R₀ C₀ : ℝ) (hC₀:0<C₀)
    (hT : ∀ x : SpaceModel,R₀<‖x‖ → ∀ i : Ix4,|H.normOriginalGlobalKillingRows x i|≤C₀) :
    ∃ x₀ : SpaceModel, ∃ _hx : H.R<‖x₀‖, ∃ p₀ : H.outside, p₀.val=H.tailSweep (0,x₀) ∧
      ∃ o : ActualOrientationOn H.outside,
        0 < o.sign p₀.val (extChartAt STModel p₀.val p₀.val)*
          (writtenCoordMatrix (originalEndWrittenFrame H p₀.val 0 x₀)).det ∧
        ∃ R > 0,∃ C > 0,∃ a b : M → ℝ,
          (∀ y ∈ H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y))) ∧
          (∀ y ∈ H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) ∧
          (∀ y ∈ H.outside,∀ t : ℝ,a (H.flow.eval t y)=a y ∧ b (H.flow.eval t y)=b y) ∧
          ∀ x : SpaceModel,max (2*R) (R+1)<‖x‖ →
            ‖a (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
            ‖b (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨x₀,hx,p₀,hp,o,hOr⟩ := originalExteriorOrientation_selectedEnd H
  obtain ⟨R,hR,C,hC,Hprice⟩ := actualOriginalBothTailContractions_decay H o R₀ C₀ hC₀ hT
  obtain ⟨hContF,hContG⟩ := actualOriginalTailBothContractions_continuous H o
  have hOne : (1:ℝ)≤R := (le_max_right H.R 1).trans hR
  have hRad : H.R≤R := (le_max_left H.R 1).trans hR
  have hRpos : 0<R := zero_lt_one.trans_le hOne
  have hδ : 0<H.selectedEnd.exponent/2 := half_pos H.selectedEnd.af.1
  have hSub : {x : SpaceModel | R<‖x‖} ⊆ {x : SpaceModel | H.R<‖x‖} :=
    fun _ hx => hRad.trans_lt hx
  obtain ⟨a,b,ha,hb,hs,hTail⟩ := actualOriginalBothPotentials_normalizedOnEnd H o
    R (H.selectedEnd.exponent/2) C C hRpos hRad hδ hC.le hC.le
    (hContF.mono hSub) (hContG.mono hSub) (fun x hx => (Hprice x hx).1)
    (fun x hx => (Hprice x hx).2)
  refine ⟨x₀,hx,p₀,hp,o,hOr,R,hRpos,C,hC,a,b,ha,hb,hs,?_⟩
  intro x hx
  simpa only [neg_div] using hTail x hx

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalMaxwell_normalized_from_same_Killing