import DOC_ACTUAL_FLOWBOX_GLOBAL_AFFINE_TIME_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualAffineProductCoordinates
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ t : H.actualOutsideOpen → ℝ, ContMDiff STModel RModel ∞ t ∧
      ∃ e : H.actualOutsideOpen ≃ ℝ × OrbitSpace H.flow H.outside,
        (∀ x, e x = (t x,H.actualOrbitProjection x)) ∧
        (∀ s : ℝ, ∀ q : OrbitSpace H.flow H.outside,
          (e.symm (s,q)).val = H.flow.eval s (e.symm (0,q)).val) := by
  obtain ⟨t,ht,shift⟩ := H.actualGlobalAffineTime
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let π : N → Q := H.actualOrbitProjection
  let run : ℝ → N → N := restrictedOrbitFlow H.flow H.outside (fun s _ h => H.outside_stationary s h)
  have hr (s : ℝ) (p : N) : t (run s p) = s + t p := shift s p
  have run_add (s u : ℝ) (p : N) : run (s+u) p = run s (run u p) :=
    Subtype.ext (H.flow.add s u p.val)
  have run_zero (p : N) : run 0 p = p := Subtype.ext (H.flow.zero p.val)
  have hπ (s : ℝ) (p : N) : π (run s p) = π p := by
    have h : π p = π (run s p) := Quotient.sound ⟨s,rfl⟩
    exact h.symm
  let normalize : N → N := fun p => run (-(t p)) p
  have normalized (s : ℝ) (p : N) : normalize (run s p) = normalize p := by
    calc
      normalize (run s p) = run (-(s+t p)) (run s p) := by
        change run (-(t (run s p))) (run s p) = _
        rw [hr]
      _ = run (-(s+t p)+s) p := (run_add _ _ _).symm
      _ = normalize p := by
        have h : -(s+t p)+s = -(t p) := by ring
        rw [h]
  have aligned (p q : N) (h : (orbitSetoid H.flow H.outside).r p q) : normalize p = normalize q := by
    obtain ⟨s,hs⟩ := h
    have he : run s p = q := Subtype.ext hs
    rw [← he]
    exact (normalized s p).symm
  let section₀ : Q → N := Quotient.lift normalize aligned
  have hsection (q : Q) : π (section₀ q) = q := by
    refine Quotient.inductionOn q ?_
    intro p
    exact hπ (-(t p)) p
  have hzero (q : Q) : t (section₀ q) = 0 := by
    refine Quotient.inductionOn q ?_
    intro p
    exact (hr (-(t p)) p).trans (neg_add_cancel _)
  let e : N ≃ ℝ × Q :=
    { toFun := fun p => (t p,π p)
      invFun := fun z => run z.1 (section₀ z.2)
      left_inv := fun p => by
        calc
          run (t p) (section₀ (π p)) = run (t p + -(t p)) p := (run_add _ _ _).symm
          _ = p := (congrArg (fun a => run a p) (add_neg_cancel _)).trans (run_zero p)
      right_inv := fun z =>
        Prod.ext ((hr z.1 (section₀ z.2)).trans (by rw [hzero,add_zero]))
          ((hπ z.1 (section₀ z.2)).trans (hsection z.2)) }
  refine ⟨t,ht,e,fun _ => rfl,?_⟩
  intro s q
  exact congrArg (H.flow.eval s) (congrArg Subtype.val (run_zero (section₀ q)).symm)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualAffineProductCoordinates
