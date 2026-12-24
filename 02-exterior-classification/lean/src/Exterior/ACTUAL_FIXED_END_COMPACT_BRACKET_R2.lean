import DOC_ACTUAL_PROPER_FREE_ACTION_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFixedEndCompactBracket
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    (K : Set H.outside) (hK : IsCompact K) :
    ∃ a b : ℝ, ∀ p ∈ K,
      Chronological H.g H.timeDirection (H.flow.eval a (H.selectedEnd.ι x)) p.val ∧
      Chronological H.g H.timeDirection p.val (H.flow.eval b (H.selectedEnd.ι x)) := by
  let y := H.selectedEnd.ι x
  let γ : ℝ → M := fun t => H.flow.eval t y
  have hy : y ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  have hline : ∀ ⦃a b : ℝ⦄, a < b → Chronological H.g H.timeDirection (γ a) (γ b) := by
    intro a b hab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator y (H.futureGeneratorOnOriginalTailOrbit hy) hab
  have hp : ∀ p ∈ (Subtype.val '' K : Set M), ∃ a b : ℝ,
      Chronological H.g H.timeDirection (γ a) p ∧
      Chronological H.g H.timeDirection p (γ b) := by
    rintro _ ⟨p,_,rfl⟩
    have ⟨hPast,hFuture⟩ := H.chronoOriginalTail_eq_sameLine x hx
    have hmem := p.property
    change p.val ∈ chronoPast H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) ∩
      chronoFuture H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) at hmem
    rw [hPast,hFuture] at hmem
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := hmem.1
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hmem.2
    exact ⟨a,b,ha,hb⟩
  obtain ⟨a,b,h⟩ := Classification.StationaryAction.compact_between_actual_line γ
    (Chronological H.g H.timeDirection) (by intro p q r h₁ h₂; exact h₁.trans h₂) hline
    (chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)
    (chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)
    (Subtype.val '' K) (hK.image continuous_subtype_val) hp
  exact ⟨a,b,fun p hp => h p.val ⟨p,hp,rfl⟩⟩

theorem ClassificationInput.actualCutOrbitShiftBound
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    {p z : H.outside} (hp : p ∈ H.cutInExterior) {a b s : ℝ}
    (before : Chronological H.g H.timeDirection (H.flow.eval a (H.selectedEnd.ι x)) z.val)
    (after : Chronological H.g H.timeDirection z.val (H.flow.eval b (H.selectedEnd.ι x)))
    (arrive : H.flow.eval s z.val = p.val) :
    s ∈ Icc (-b) (-a) := by
  let y := H.selectedEnd.ι x
  let γ : ℝ → M := fun t => H.flow.eval t y
  have hy : y ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  let p₀ : H.outside := H.originalTailStationaryLine y hy 0
  have sy : y ∈ range H.cut.inclusion :=
    ⟨H.selectedEnd.cutChart x,(H.selectedEnd.sameCut (H.beyond_original_radius.trans hx)).symm⟩
  have hp₀ : p₀ ∈ H.cutInExterior := by
    change H.flow.eval 0 y ∈ range H.cut.inclusion
    rw [H.flow.zero]
    exact sy
  have no_cut_chrono {u v : H.outside} (hu : u ∈ H.cutInExterior) (hv : v ∈ H.cutInExterior)
      (ch : Chronological H.g H.timeDirection u.val v.val) : False := by
    have forget {p q : H.outside} (cin : CausalIn H.g H.timeDirection H.outside p q) :
        CausalReach H.g H.timeDirection p.val q.val := by
      induction cin with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ step ih =>
          obtain ⟨c,h0,h1,_,hc,hd⟩ := step
          exact ih.tail ⟨c,h0,h1,hc,hd⟩
    have eq : u.val = v.val :=
      H.cut.acausal u.val hu v.val hv (forget (H.outside_causal_of_chronological ch))
    rw [eq] at ch
    exact H.outside_chronological_irrefl v ch
  have line : ∀ ⦃a b : ℝ⦄, a < b → Chronological H.g H.timeDirection (γ a) (γ b) := by
    intro a b hab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator y (H.futureGeneratorOnOriginalTailOrbit hy) hab
  constructor
  · by_contra nh
    have hs : s < -b := lt_of_not_ge nh
    have hh := H.stationary_chronological s after
    rw [arrive,← H.flow.add] at hh
    have hh' : Chronological H.g H.timeDirection p.val (γ (s+b)) := hh
    exact no_cut_chrono hp hp₀ (hh'.trans (line (show s+b<0 by linarith only [hs])))
  · by_contra nh
    have hs : -a < s := lt_of_not_ge nh
    have hh := H.stationary_chronological s before
    rw [← H.flow.add,arrive] at hh
    have hh' : Chronological H.g H.timeDirection (γ (s+a)) p.val := hh
    exact no_cut_chrono hp₀ hp ((line (show 0<s+a by linarith only [hs])).trans hh')

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFixedEndCompactBracket
#print axioms EMClassification.ClassificationInput.actualCutOrbitShiftBound
