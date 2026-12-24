import DOC_ACTUAL_COVER_ORBIT_LEG_ADD_R2

open Set
open scoped Manifold
namespace EMClassification

private theorem actualPathClass_sigma_of_suffixCast
    {X : Type*} [TopologicalSpace X] {a x u v : X}
    (c : Path.Homotopic.Quotient a x) (l : Path x u) (r : Path x v)
    (e : u = v)
    (h : Path.Homotopic.Quotient.mk (r.cast rfl e) = Path.Homotopic.Quotient.mk l) :
    (⟨u,c.trans (Path.Homotopic.Quotient.mk l)⟩ : actualPathClassCover a) =
      ⟨v,c.trans (Path.Homotopic.Quotient.mk r)⟩ := by
  cases e
  rw [Path.cast_rfl_rfl] at h
  exact congrArg (fun q => (⟨u,c.trans q⟩ : actualPathClassCover a)) h.symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The exact stationary action law on the original path-class cover.
The proof uses the real endpoint transport from the same H.flow law. -/
theorem ClassificationInput.actualCoverOrbitEval_add
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (s t : ℝ) (y : actualPathClassCover a) :
    H.actualCoverOrbitEval a (s+t) y =
      H.actualCoverOrbitEval a s (H.actualCoverOrbitEval a t y) := by
  obtain ⟨x,c⟩ := y
  let l := H.actualCoverOrbitLeg x (s+t)
  let r := (H.actualCoverOrbitLeg x t).trans (H.actualCoverOrbitLeg (H.actualCoverOrbitClock x t) s)
  have e := H.actualCoverOrbitClock_add x s t
  have hh := Path.Homotopic.Quotient.eq.mpr (H.actualCoverOrbitLeg_add_homotopic x s t)
  have he := actualPathClass_sigma_of_suffixCast c l r e hh
  change (⟨_,c.trans (Path.Homotopic.Quotient.mk l)⟩ : actualPathClassCover a) =
    ⟨_,(c.trans (Path.Homotopic.Quotient.mk (H.actualCoverOrbitLeg x t))).trans
        (Path.Homotopic.Quotient.mk (H.actualCoverOrbitLeg (H.actualCoverOrbitClock x t) s))⟩
  change (⟨_,c.trans (Path.Homotopic.Quotient.mk l)⟩ : actualPathClassCover a) =
    ⟨_,c.trans (Path.Homotopic.Quotient.mk
      ((H.actualCoverOrbitLeg x t).trans (H.actualCoverOrbitLeg (H.actualCoverOrbitClock x t) s)))⟩ at he
  rw [Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.trans_assoc] at he
  exact he

theorem ClassificationInput.actualCoverOrbitEval_zero
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (y : actualPathClassCover a) :
    H.actualCoverOrbitEval a 0 y = y := by
  obtain ⟨x,c⟩ := y
  let r := H.actualCoverOrbitLeg x 0
  have e := H.actualCoverOrbitClock_zero x
  have hPath : (Path.refl x).cast rfl e = r := by
    ext z
    change x.val = (H.actualCoverOrbitClock x (0+(0-0)*(z : ℝ))).val
    simp only [sub_self,zero_mul,add_zero,H.actualCoverOrbitClock_zero]
  have he := actualPathClass_sigma_of_suffixCast c r (Path.refl x) e (congrArg _ hPath)
  change H.actualCoverOrbitEval a 0 ⟨x,c⟩ = ⟨x,c.trans (Path.Homotopic.Quotient.mk (Path.refl x))⟩ at he
  simpa only [Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl] using he

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCoverOrbitEval_add
#print axioms EMClassification.ClassificationInput.actualCoverOrbitEval_zero
