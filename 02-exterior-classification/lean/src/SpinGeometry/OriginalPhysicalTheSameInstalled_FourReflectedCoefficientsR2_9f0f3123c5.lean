import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5

/-! The actual cap chosen by the positive filling uses the very same
angular fields on both pages. Its radius is read in the canonical
regular coordinate, not in a new angular room or cutoff. This earns
the model premise of the genuine stationary copy-exchange theorem. -/
namespace EMClassification.Tod4
open Set Matrix ContinuousLinearMap Topology
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M U E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T N : Type*} [Fintype N]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L N} {S₀ : Set ℝ}

/-- The very same normalization, lapse weight, spatial radial
weight, angular metric and drift read the absolute radial slot.
This is an equality in the actual cap fields before the 4D pull. -/
theorem c30rTod2_each_installed_original_cap_coefficient_is_exactly_read_at_the_absolute_value_of_its_own_signed_radius
    (P : C30RTod5OriginalAngularCapSeed R S₀) (j : T) (s x : ℝ) (y : E) :
    let a := P.producesIntrinsicCaps
    let w := (s,L (x,y))
    let v := (s,L (|x|,y))
    a.timeWeight j w=a.timeWeight j v ∧ a.radialWeight j w=a.radialWeight j v ∧
      a.screen j w=a.screen j v ∧ a.drift j w=a.drift j v := by
  intro a w v
  let k := R.label j
  let b (z : ℝ×SpaceModel) : ℝ :=
    match P.kind k with
    | .asymptoticallyFlat =>
      c30rTod5TrueOuterRadius (P.scale k) (3*P.scale k-|(L.symm z.2).1/P.gapUnits k|)
    | _ => c30rTod5PhysicalSignedEndRadius (P.scale k) ((L.symm z.2).1/P.gapUnits k)
  let η (z : ℝ×SpaceModel) : ℝ×E := (z.1,(L.symm z.2).2)
  have q : η w=η v := by simp only [η,w,v,L.symm_apply_apply]
  have h : b w=b v := by
    change (match P.kind k with
      | .asymptoticallyFlat =>
        c30rTod5TrueOuterRadius (P.scale k) (3*P.scale k-|(L.symm (L (x,y))).1/P.gapUnits k|)
      | _ => c30rTod5PhysicalSignedEndRadius (P.scale k) ((L.symm (L (x,y))).1/P.gapUnits k)) =
      (match P.kind k with
      | .asymptoticallyFlat =>
        c30rTod5TrueOuterRadius (P.scale k) (3*P.scale k-|(L.symm (L (|x|,y))).1/P.gapUnits k|)
      | _ => c30rTod5PhysicalSignedEndRadius (P.scale k) ((L.symm (L (|x|,y))).1/P.gapUnits k))
    simp only [L.symm_apply_apply,abs_div,abs_abs,c30rTod5PhysicalSignedEndRadius]
    all_goals cases P.kind k <;> simp only [abs_div,abs_abs]
  let T₀ (z : ℝ×SpaceModel) :=
    (P.timeUnits k)^2*(match P.kind k with
      | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1/(c30rTod5TrueADMEndQ z.1)^2
      | .nondegenerate => P.Γ j (η z)*(P.κ k*b z)^2
      | .degenerate => P.Γ j (η z)*(b z)^2)
  let R₀ (z : ℝ×SpaceModel) :=
    (match P.kind k with
      | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1
      | .nondegenerate => P.Γ j (η z)
      | .degenerate => P.Γ j (η z)/(b z)^2)/(P.gapUnits k)^2
  let G₀ (z : ℝ×SpaceModel) :=
    (match P.kind k with
      | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1*(b z)^2
      | _ => (1:ℝ)) • P.γ j (η z)
  let Z₀ (z : ℝ×SpaceModel) :=
    (P.timeUnits k) • (match P.kind k with
      | .asymptoticallyFlat => 0
      | .nondegenerate => P.Y j (η z)
      | .degenerate => P.Y j (η z)+b z • P.W j (η z))
  have t : w.1=v.1 := rfl
  change T₀ w=T₀ v ∧ R₀ w=R₀ v ∧ G₀ w=G₀ v ∧ Z₀ w=Z₀ v
  refine ⟨?_,?_,?_,?_⟩
  · unfold T₀
    rw [t,q,h]
  · unfold R₀
    rw [t,q,h]
  · unfold G₀
    rw [t,q,h]
  · unfold Z₀
    rw [q,h]

/-- Exact coefficients for the already installed model on the
opposite page. The time sign and angular field are unchanged;
nothing is moved to a different angular cap or into the original
spacetime from a virtual point. -/
theorem c30rTod2_the_true_installed_canonical_models_pay_their_actual_signed_radius_reflection_input_in_all_original_rooms
    (P : C30RTod5OriginalAngularCapSeed R S₀)
    (M : T→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ)
    (same : ∀ j,M j=P.producesIntrinsicCaps.writtenModel j)
    (s : ℝ) (S : s∈S₀) :
    let C := A.closedWrittenDoubleCover.repackNative L
    ∀ j : T,∃ (a r : ℝ×E→ℝ) (γ : (ℝ×E)→E→L[ℝ]E→L[ℝ]ℝ) (Z : (ℝ×E)→E),
      ∀ x : ActualFillingDouble d,x∈(C.chart (.inr j)).source→x.val.2∈R.side (R.label j)→
        ∀ u v,
        let y := L.symm (C.chart (.inr j) x)
        let w := (|y.1|,y.2)
        actualFillingPair4 (M j s (C.chart (.inr j) x)) u v=
          c30rTod5StationaryPhysicalCappedTube (a w) (r w) (γ w) (Z w)
            (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) := by
  intro C j
  let C₀ := P.producesIntrinsicCaps
  refine ⟨fun w=>C₀.timeWeight j (s,L w),fun w=>C₀.radialWeight j (s,L w),
    fun w=>C₀.screen j (s,L w),fun w=>C₀.drift j (s,L w),?_⟩
  intro x X _ u v y w
  let z := C.chart (.inr j) x
  have Z : z∈(C.chart (.inr j)).target := (C.chart (.inr j)).map_source X
  have xy : L (y.1,y.2)=z := by
    change L (L.symm z)=z
    exact L.apply_symm_apply z
  have rates := c30rTod2_each_installed_original_cap_coefficient_is_exactly_read_at_the_absolute_value_of_its_own_signed_radius
    P j s y.1 y.2
  change
    C₀.timeWeight j (s,L (y.1,y.2))=C₀.timeWeight j (s,L w) ∧
    C₀.radialWeight j (s,L (y.1,y.2))=C₀.radialWeight j (s,L w) ∧
    C₀.screen j (s,L (y.1,y.2))=C₀.screen j (s,L w) ∧
    C₀.drift j (s,L (y.1,y.2))=C₀.drift j (s,L w) at rates
  rw [xy] at rates
  change actualFillingPair4 (M j s z) u v=_
  rw [same j,(C₀.actualModelRead j s z S Z).2 u v,rates.1,rates.2.1,rates.2.2.1,rates.2.2.2]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_each_installed_original_cap_coefficient_is_exactly_read_at_the_absolute_value_of_its_own_signed_radius
#print axioms EMClassification.Tod4.c30rTod2_the_true_installed_canonical_models_pay_their_actual_signed_radius_reflection_input_in_all_original_rooms

