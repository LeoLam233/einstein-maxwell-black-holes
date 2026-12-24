import DOC_ACTUAL_FLOWBOX_GLOBAL_AFFINE_TIME_R2
import Mathlib.Topology.IsLocalHomeomorph
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The time coordinate is the real stationary group parameter and the angle is
the moving original angle.  This argument does not assert global injectivity of
the immersion or of the projected radial/angular map (C30R 2386--2422). -/
theorem ClassificationInput.other_end_actual_the_balanced_physical_section_has_one_full_stationary_collar_and_its_true_quotient_graph_formula
    (H : ClassificationInput (M:=M) (S:=S))
    {R C : Type*} [TopologicalSpace R] [TopologicalSpace C]
    (P : StationaryFlow C) (pcont : ∀ s : ℝ, Continuous (P.eval s))
    (i : R × C → H.actualOutsideOpen) :
    let J : ℝ × (R × C) → H.actualOutsideOpen := fun z =>
      restrictedOrbitFlow H.flow H.outside (fun s _ hp => H.outside_stationary s hp)
        z.1 (i (z.2.1,P.eval (-z.1) z.2.2))
    let F : ℝ × (R × C) → M := fun z => (J z).val
    IsLocalHomeomorphOn F {z | z.1 = 0} →
      IsLocalHomeomorph F ∧ IsOpen (range F) ∧
      range F = saturation H.flow (range (fun z => (i z).val)) ∧ range F ⊆ H.outside ∧
      (∀ s : ℝ, ∀ z : ℝ × (R × C),
        F (s+z.1,z.2.1,P.eval s z.2.2) = H.flow.eval s (F z)) ∧
      (∀ z : ℝ × (R × C), let c : ℝ → M := fun s => F (s+z.1,z.2.1,P.eval s z.2.2)
        ContMDiff RModel STModel ∞ c ∧ ∀ s : ℝ, velocity c s = H.T (c s)) ∧
      (∃ u : H.actualOutsideOpen → ℝ, ContMDiff STModel RModel ∞ u ∧
        ∀ z : ℝ × (R × C), u (J z) = z.1 + u (i (z.2.1,P.eval (-z.1) z.2.2))) ∧
      (∀ h : R × C → ℝ, ∀ x : R × C, H.actualOrbitProjection (J (h x,x)) =
        H.actualOrbitProjection (i (x.1,P.eval (-(h x)) x.2))) := by
  classical
  dsimp only
  let J : ℝ × (R × C) → H.actualOutsideOpen := fun z =>
    restrictedOrbitFlow H.flow H.outside (fun s _ hp => H.outside_stationary s hp)
        z.1 (i (z.2.1,P.eval (-z.1) z.2.2))
  let F : ℝ × (R × C) → M := fun z => (J z).val
  intro atZero
  change IsLocalHomeomorphOn F {z | z.1 = 0} at atZero
  have cancelP (s t : ℝ) (y : C) : P.eval (-(s+t)) (P.eval s y) = P.eval (-t) y := by
    rw [← P.add]; congr 1; ring
  have cov (s : ℝ) (z : ℝ × (R × C)) :
      F (s+z.1,z.2.1,P.eval s z.2.2) = H.flow.eval s (F z) := by
    change H.flow.eval (s+z.1) (i (z.2.1,P.eval (-(s+z.1)) (P.eval s z.2.2))).val =
      H.flow.eval s (H.flow.eval z.1 (i (z.2.1,P.eval (-z.1) z.2.2)).val)
    rw [cancelP,H.flow.add]
  let shift (s : ℝ) : (ℝ × (R × C)) ≃ₜ (ℝ × (R × C)) :=
    { toFun := fun z => (s+z.1,z.2.1,P.eval s z.2.2)
      invFun := fun z => (-s+z.1,z.2.1,P.eval (-s) z.2.2)
      left_inv := by rintro ⟨t,r,y⟩; simp [← P.add,P.zero]
      right_inv := by rintro ⟨t,r,y⟩; simp [← P.add,P.zero]
      continuous_toFun := (continuous_const.add continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((pcont s).comp (continuous_snd.comp continuous_snd)))
      continuous_invFun := (continuous_const.add continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((pcont (-s)).comp (continuous_snd.comp continuous_snd))) }
  let move (s : ℝ) : M ≃ₜ M :=
    { toFun := H.flow.eval s
      invFun := H.flow.eval (-s)
      left_inv := by intro x; rw [← H.flow.add,neg_add_cancel,H.flow.zero]
      right_inv := by intro x; rw [← H.flow.add,add_neg_cancel,H.flow.zero]
      continuous_toFun := (H.metric_stationary s).1.continuous
      continuous_invFun := (H.metric_stationary (-s)).1.continuous }
  have loc : IsLocalHomeomorph F := by
    intro z
    have m : MapsTo (shift z.1).symm {z} {w | w.1=0} := by
      intro w hw
      have hw' : w = z := mem_singleton_iff.mp hw
      subst w
      change -z.1 + z.1 = 0
      exact neg_add_cancel _
    have e1 : IsLocalHomeomorphOn (F ∘ (shift z.1).symm) {z} :=
      atZero.comp (shift z.1).symm.isLocalHomeomorph.isLocalHomeomorphOn m
    have e2 : IsLocalHomeomorphOn (move z.1 ∘ (F ∘ (shift z.1).symm)) {z} :=
      ((move z.1).isLocalHomeomorph.isLocalHomeomorphOn (s:=univ)).comp e1 (mapsTo_univ _ _)
    have he : move z.1 ∘ (F ∘ (shift z.1).symm) = F := by
      funext w
      change H.flow.eval z.1 (F ((shift z.1).symm w)) = F w
      calc
        _ = F (shift z.1 ((shift z.1).symm w)) := (cov z.1 _).symm
        _ = _ := congrArg F ((shift z.1).apply_symm_apply w)
    rw [he] at e2
    exact e2 z (mem_singleton z)
  have ho : IsOpen (range F) := by
    rw [← image_univ]; exact loc.isOpenMap _ isOpen_univ
  have hs : range F = saturation H.flow (range (fun z => (i z).val)) := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨z.1,(i (z.2.1,P.eval (-z.1) z.2.2)).val,⟨_,rfl⟩,rfl⟩
    · rintro _ ⟨s,_,⟨⟨r,y⟩,rfl⟩,rfl⟩
      refine ⟨(s,r,P.eval s y),?_⟩
      change H.flow.eval s (i (r,P.eval (-s) (P.eval s y))).val = H.flow.eval s (i (r,y)).val
      rw [← P.add,neg_add_cancel,P.zero]
  have inc : range F ⊆ H.outside := by
    rintro _ ⟨z,rfl⟩; exact (J z).property
  refine ⟨loc,ho,hs,inc,cov,?_,?_,?_⟩
  · intro z
    let c : ℝ → M := fun s => F (s+z.1,z.2.1,P.eval s z.2.2)
    change ContMDiff RModel STModel ∞ c ∧ ∀ s : ℝ, velocity c s = H.T (c s)
    have e : c = (fun s : ℝ => H.flow.eval s (F z)) := funext fun s => cov s z
    rw [e]
    exact H.complete_generator (F z)
  · obtain ⟨u,hu,read⟩ := H.actualGlobalAffineTime
    exact ⟨u,hu,fun z => read z.1 (i (z.2.1,P.eval (-z.1) z.2.2))⟩
  · intro h x
    apply Eq.symm
    exact Quotient.sound ⟨h x,rfl⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_balanced_physical_section_has_one_full_stationary_collar_and_its_true_quotient_graph_formula
