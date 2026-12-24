import DOC_ACTUAL_FLOWBOX_AFFINE_PRODUCT
import DOC_ACTUAL_FLOWBOX_LOCAL_REPRESENTATIVE

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualSmoothAffineProduct
    (H : ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ t : H.actualOutsideOpen → ℝ, ContMDiff STModel RModel ∞ t ∧
      ∃ e : H.actualOutsideOpen ≃ ℝ × OrbitSpace H.flow H.outside,
        ContMDiff STModel (RModel.prod CutModel) ∞ e ∧
        ContMDiff (RModel.prod CutModel) STModel ∞ e.symm ∧
        (∀ p, e p = (t p,H.actualOrbitProjection p)) ∧
        (∀ s : ℝ, ∀ q : OrbitSpace H.flow H.outside,
          (e.symm (s,q)).val = H.flow.eval s (e.symm (0,q)).val) := by
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨t,ht,e,coord,flow⟩ := H.actualAffineProductCoordinates
  let π : N → Q := H.actualOrbitProjection
  let σ : Q → N := fun q => e.symm (0,q)
  let run : ℝ → N → N := restrictedOrbitFlow H.flow H.outside (fun s _ h => H.outside_stationary s h)
  have hRun : ContMDiff (RModel.prod STModel) STModel ∞ (fun p : ℝ × N => run p.1 p.2) := by
    apply (ContMDiff.subtypeVal_comp_iff N _).mp
    have hp : ContMDiff (RModel.prod STModel) (RModel.prod STModel) ∞
        (fun p : ℝ × N => (p.1,p.2.val)) :=
      contMDiff_fst.prodMk ((contMDiff_subtype_val (I:=STModel) (U:=N)).comp contMDiff_snd)
    exact H.flow_smooth.comp hp
  have hz : ContMDiff CutModel STModel ∞ σ := by
    intro q₀
    obtain ⟨U,hq₀,l,hl,read⟩ := H.actualOrbitLocalRepresentative q₀
    have hneg : ContMDiff RModel RModel ∞ (fun s : ℝ => -s) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.neg)
    have hN : ContMDiff CutModel STModel ∞ (fun q : U => run (-(t (l q))) (l q)) :=
      hRun.comp ((hneg.comp (ht.comp hl)).prodMk hl)
    have hσ : ContMDiff CutModel STModel ∞ (fun q : U => σ q.val) := by
      apply hN.congr
      intro q
      have hp : e (l q) = (t (l q),q.val) := by
        rw [coord, read]
      have hph : (l q).val = H.flow.eval (t (l q)) (σ q.val).val :=
        (congrArg Subtype.val (e.symm_apply_apply (l q)).symm).trans
          ((congrArg (fun z => (e.symm z).val) hp).trans (flow (t (l q)) q.val))
      apply Subtype.ext
      change (σ q.val).val = H.flow.eval (-(t (l q))) (l q).val
      rw [hph,← H.flow.add,neg_add_cancel,H.flow.zero]
    exact (contMDiffAt_subtype_iff (I:=CutModel) (I':=STModel) (U:=U) (f:=σ)).mp
      (hσ ⟨q₀,hq₀⟩)
  have hInv : ContMDiff (RModel.prod CutModel) STModel ∞ e.symm := by
    have hf : ContMDiff (RModel.prod CutModel) STModel ∞
        (fun z : ℝ × Q => run z.1 (σ z.2)) :=
      hRun.comp (contMDiff_fst.prodMk (hz.comp contMDiff_snd))
    apply hf.congr
    intro z
    exact Subtype.ext (flow z.1 z.2)
  have hπ : ContMDiff STModel CutModel ∞ π := H.actualOrbitProjection_smooth
  exact ⟨t,ht,e,(ht.prodMk hπ).congr coord,hInv,coord,flow⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualSmoothAffineProduct
