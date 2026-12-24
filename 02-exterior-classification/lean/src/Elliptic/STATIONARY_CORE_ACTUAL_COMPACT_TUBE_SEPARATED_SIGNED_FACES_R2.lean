import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import CAUSAL_ACTUAL_COVER_TUBE_BARRIER

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The true stationary orbit tube of a compact lift of the quotient is
compact. Its two end faces are genuinely separated in the original causal
relation by a single fixed original far orbit event. No global temporal
function is used in constructing this separation. -/
theorem ClassificationInput.actualStationary_core_compact_tube_has_separated_signed_faces
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (X : H.R<‖x‖) (K : Set H.outside) (Kc : IsCompact K) :
    let Φ := Prod.snd∘H.actualOrbitActionMap
    let y := H.selectedEnd.ι x
    ∃ R>0,IsCompact (Φ '' (Icc (-R) R ×ˢ K)) ∧
      (∀ p∈K,Chronological H.g H.timeDirection (Φ (-R,p)).val (H.flow.eval 0 y) ∧
        Chronological H.g H.timeDirection (H.flow.eval 0 y) (Φ (R,p)).val) ∧
      ∀ p∈K,∀ q∈K,¬ CausalIn H.g H.timeDirection H.outside (Φ (R,p)) (Φ (-R,q)) := by
  intro Φ y
  let _ : T2Space M := H.hausdorff
  obtain ⟨a,b,L⟩ := H.actualFixedEndCompactBracket x X K Kc
  let r := |a|+|b|+1
  have r0 : 0<r := by dsimp only [r]; positivity
  have y0 : y∈endTail H.selectedEnd.ι H.R := ⟨x,X,rfl⟩
  have T : Continuous Φ := continuous_snd.comp H.actualOrbitActionMap_continuous
  have line {s t : ℝ} (st : s<t) :
      Chronological H.g H.timeDirection (H.flow.eval s y) (H.flow.eval t y) :=
    actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator y (H.futureGeneratorOnOriginalTailOrbit y0) st
  have left : -r+b<0 := by
    have B := le_abs_self b
    dsimp only [r]
    linarith only [B,abs_nonneg a]
  have right : 0<r+a := by
    have A := neg_le_abs a
    dsimp only [r]
    linarith only [A,abs_nonneg b]
  have signed (p : H.outside) (P : p∈K) :
      Chronological H.g H.timeDirection (Φ (-r,p)).val (H.flow.eval 0 y) ∧
        Chronological H.g H.timeDirection (H.flow.eval 0 y) (Φ (r,p)).val := by
    have hp := H.stationary_chronological (-r) (L p P).2
    have hq := H.stationary_chronological r (L p P).1
    change Chronological H.g H.timeDirection (H.flow.eval (-r) p.val)
      (H.flow.eval (-r) (H.flow.eval b y)) at hp
    change Chronological H.g H.timeDirection (H.flow.eval r (H.flow.eval a y))
      (H.flow.eval r p.val) at hq
    rw [←H.flow.add] at hp hq
    exact ⟨hp.trans (line left),(line right).trans hq⟩
  refine ⟨r,r0,(isCompact_Icc.prod Kc).image T,signed,fun p P q Q h=>?_⟩
  have strict := (signed q Q).1.trans (signed p P).2
  have C := H.outside_causal_of_chronological strict
  have S := actualRelativeCausal_antisymm H.g H.timeDirection H.outside H.globally_hyperbolic.1 C h
  rw [←S] at strict
  exact H.outside_chronological_irrefl _ strict

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualStationary_core_compact_tube_has_separated_signed_faces
