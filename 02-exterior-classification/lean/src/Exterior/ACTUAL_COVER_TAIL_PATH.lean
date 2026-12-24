import DOC_ACTUAL_COVER_TAIL_SEPARATION_R2
import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside} {R : ℝ}
    {hR : H.R < R} {F : ActualEndUnitSphere → actualPathClassCover x0}
    {x y : actualPathClassCover x0}

theorem NormalLeg.lifted_jet (L : H.NormalLeg x0 x y) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ContinuousAt L.lifted b ∧ H.coverPoint x0 ∘ L.lifted =ᶠ[𝓝 b] L.physical := by
  have hp : L.path b ∈ L.D.O := (L.arc_true b hb).1
  have hd : ContinuousAt L.path b := (L.arc_true.position_jet hb).continuousAt
  exact ⟨(L.D.cont.continuousAt (L.D.openO.mem_nhds hp)).comp hd,
    (hd.eventually (L.D.openO.eventually_mem hp)).mono (fun _ h => L.D.project _ h)⟩

theorem TailSheet.read_curve (D : H.TailSheet x0 hR F)
    (L : H.NormalLeg x0 x y) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    {q : ℝ × H.FarLabel} (hq : L.lifted b = D.eval q) :
    ∃ r : ℝ → ℝ × SpaceModel, r b = (q.1,q.2.val) ∧ ContinuousAt r b ∧
      (∀ᶠ t in 𝓝 b, H.flow.eval (r t).1 (H.selectedEnd.ι (r t).2) = L.physical t) ∧
      (∀ᶠ t in 𝓝 b, L.lifted t ∉ D.openSide → ‖(r t).2‖ ≤ R) := by
  obtain ⟨σ,hσ,hback,hf⟩ := actual_open_sheet D.eval D.openMap univ isOpen_univ
    D.injective.injOn q
  have hin : L.lifted b ∈ D.eval '' univ := ⟨q,mem_univ _,hq.symm⟩
  have ho := D.openMap _ isOpen_univ
  obtain ⟨hc,he⟩ := L.lifted_jet hb
  let z := σ ∘ L.lifted
  let r : ℝ → ℝ × SpaceModel := fun t => ((z t).1,(z t).2.val)
  have hz : ContinuousAt z b := (hσ.continuousAt (ho.mem_nhds hin)).comp hc
  have hzq : z b = q := (congrArg σ hq).trans (hback _ (mem_univ _))
  have hpre : ∀ᶠ t in 𝓝 b, D.eval (z t) = L.lifted t :=
    (hc.eventually (ho.eventually_mem hin)).mono (fun _ h => (hf _ h).2)
  refine ⟨r,congrArg (fun a : ℝ × H.FarLabel => (a.1,a.2.val)) hzq,
    hz.fst.prodMk (continuous_subtype_val.continuousAt.comp hz.snd),?_,?_⟩
  · filter_upwards [hpre,he] with t ht ht'
    exact (H.tailRun_val (z t)).symm.trans ((congrArg Subtype.val
      (congrFun D.proj (z t)).symm).trans
        ((congrArg (H.coverPoint x0) ht).trans ht'))
  · filter_upwards [hpre] with t ht
    exact fun hn => le_of_not_gt fun hh => hn ⟨z t,hh,ht⟩

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.lifted_jet
#print axioms EMClassification.ClassificationInput.TailSheet.read_curve
