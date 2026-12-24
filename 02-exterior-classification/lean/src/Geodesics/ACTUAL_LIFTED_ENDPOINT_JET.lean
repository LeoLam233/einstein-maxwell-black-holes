import GEODESIC_ACTUAL_LIFTED_CHAIN_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0}

/-- A lifted variation through one event. Only the projected curve
needs derivatives; these are genuine manifold derivatives read in
every overlapping physical chart. -/
structure CoverJet (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    (x : actualPathClassCover x0) (w : TVec (H.coverPoint x0 x))
    (c : ℝ → actualPathClassCover x0) : Prop where
  val : c 0 = x
  cont : ContinuousAt c 0
  read : ∀ p : M, H.coverPoint x0 x ∈ (extChartAt STModel p).source →
    HasDerivAt ((extChartAt STModel p) ∘ (H.coverPoint x0 ∘ c))
      (chartForward p (H.coverPoint x0 x) w) 0

namespace CoverJet
variable {w : TVec (H.coverPoint x0 x)} {c : ℝ → actualPathClassCover x0}

theorem of_projected (hc : c 0 = x) (hcont : ContinuousAt c 0)
    (f : ℝ → M) (hF : H.coverPoint x0 ∘ c =ᶠ[𝓝 0] f)
    (hd : MDifferentiableAt RModel STModel f 0)
    (hw : velocity f 0 = w) : H.CoverJet x0 x w c := by
  have he : f 0 = H.coverPoint x0 x :=
    hF.self_of_nhds.symm.trans (congrArg (H.coverPoint x0) hc)
  refine ⟨hc,hcont,?_⟩
  intro p hp
  obtain ⟨h,_⟩ := chronologyActualForwardChartJet f p 0 hd (he.symm ▸ hp)
  have h' : HasDerivAt (extChartAt STModel p ∘ f) (chartForward p (f 0) (velocity f 0)) 0 := h
  have hh : chartForward p (f 0) (velocity f 0) = chartForward p (H.coverPoint x0 x) w := by
    have h1 := congrArg (chartForward p (f 0)) hw
    exact h1.trans (congrArg (fun q => chartForward p q w) he)
  rw [hh] at h'
  exact h'.congr_of_eventuallyEq (hF.fun_comp _)

theorem reverse (h : H.CoverJet x0 x w c) :
    H.CoverJet x0 x (-w) (fun t => c (-t)) := by
  have hz : c (-0) = x := by rw [neg_zero,h.val]
  refine ⟨hz,?_,?_⟩
  · have he : ContinuousAt c (-(0:ℝ)) := by rw [neg_zero];exact h.cont
    exact he.comp continuousAt_id.neg
  intro p hp
  have hd : HasDerivAt (fun t : ℝ => -t) (-1:ℝ) 0 := (hasDerivAt_id (0:ℝ)).neg
  have h' : HasDerivAt (extChartAt STModel p ∘ (H.coverPoint x0 ∘ c))
      (chartForward p (H.coverPoint x0 x) w) (-0) := by rw [neg_zero];exact h.read p hp
  have hg := h'.scomp (0:ℝ) hd
  rw [neg_one_smul] at hg
  rw [map_neg]
  exact hg

theorem coord (h : H.CoverJet x0 x w c) (D : H.NormalStation x0) (hx : x ∈ D.site) :
    HasDerivAt (D.coord ∘ c) (chartForward D.center (H.coverPoint x0 x) w) 0 :=
  h.read D.center (D.at_source hx)

theorem nearby (h : H.CoverJet x0 x w c) (D : H.NormalStation x0) (hx : x ∈ D.site) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ D.site :=
  h.cont.continuousWithinAt.eventually (D.openSite.eventually_mem (h.val.symm ▸ hx))

end CoverJet

/-- The derivative of the inverse chart along an actual written
curve, including at endpoints when the chart derivative is given. -/
theorem inverseChart_velocity (p : M) {c : ℝ → SpaceTimeModel} {v : SpaceTimeModel}
    {t : ℝ} (hc : HasDerivAt c v t) (hx : c t ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    MDifferentiableAt RModel STModel (e.symm ∘ c) t ∧
      velocity (e.symm ∘ c) t = mfderiv STModel STModel e.symm (c t) v := by
  let e := extChartAt STModel p
  have hdm : MDifferentiableAt RModel STModel c t := hc.differentiableAt.mdifferentiableAt
  have hs := mdifferentiableWithinAt_extChartAt_symm (I := STModel) (x := p) hx
  rw [show Set.range STModel = Set.univ from by simp [STModel],mdifferentiableWithinAt_univ] at hs
  have hsm : MDifferentiableAt STModel STModel e.symm (c t) := hs
  have hOne : mfderiv RModel STModel c t (show TangentSpace RModel t from (1:ℝ)) =
        (show TangentSpace STModel (c t) from v) := by
    rw [mfderiv_eq_fderiv,hc.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have hcomp := congrArg
    (fun K : TangentSpace RModel t →L[ℝ] TVec (e.symm (c t)) =>
      K (show TangentSpace RModel t from (1 : ℝ)))
    (mfderiv_comp t hsm hdm)
  exact ⟨hsm.comp t hdm,hcomp.trans (congrArg (mfderiv STModel STModel e.symm (c t)) hOne)⟩

theorem NormalStation.any_jet (D : H.NormalStation x0) (hx : x ∈ D.site)
    (w : TVec (H.coverPoint x0 x)) :
    ∃ c : ℝ → actualPathClassCover x0, H.CoverJet x0 x w c := by
  let v := chartForward D.center (H.coverPoint x0 x) w
  let a := fun t : ℝ => D.coord x + t • v
  have h0 : a 0 = D.coord x := by simp [a]
  have ha : HasDerivAt a v 0 := by
    have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const v
    exact h.const_add _
  have hO : a 0 ∈ D.O := h0.symm ▸ D.B.point_mem (D.point hx)
  have hl : ContinuousAt D.lift (a 0) := D.cont.continuousAt (D.openO.mem_nhds hO)
  have hL : D.lift (a 0) = x := by rw [h0]; exact D.back x hx
  have he : H.coverPoint x0 ∘ (D.lift ∘ a) =ᶠ[𝓝 0] D.chart.symm ∘ a := by
    filter_upwards [ha.continuousAt.eventually (D.openO.eventually_mem hO)] with t ht
    exact D.project _ ht
  obtain ⟨hd,hv⟩ := inverseChart_velocity D.center ha (D.sub hO)
  refine ⟨D.lift ∘ a,CoverJet.of_projected hL (hl.comp ha.continuousAt) (D.chart.symm ∘ a) he hd ?_⟩
  exact hv.trans ((congrArg (fun q => mfderiv STModel STModel D.chart.symm q v) h0).trans
    (chartBackward_forward D.center _ (D.at_source hx) w))

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.CoverJet.of_projected
#print axioms EMClassification.ClassificationInput.CoverJet.reverse
#print axioms EMClassification.ClassificationInput.CoverJet.coord
#print axioms EMClassification.ClassificationInput.CoverJet.nearby
#print axioms EMClassification.ClassificationInput.inverseChart_velocity
#print axioms EMClassification.ClassificationInput.NormalStation.any_jet
