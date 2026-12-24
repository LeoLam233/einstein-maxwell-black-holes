import C30RTod5SameDoubleNativeLorentzR2
import C30RTod5ExactOpenCopiesOfTheUnchangedCoreR2
import C30RTod5TheCanonicalOriginalOrbitCoreChartsSupplyTheirExactNativeFillingEntriesR3
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- The actual old saturated open tube embeds in either side of the
native repacked filling, preserving the full original quotient chart
germ, not just the point. The original orbit space is its native
SpaceModel manifold throughout; no manifold structure on a different
product space is substituted. Every actual old chart covering a point
of the tube is preserved. -/
theorem c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies
    {Q E T : Type*} [TopologicalSpace Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
    (K O : Set Q) (Oo : IsOpen O) (OK : O⊆K) (x₀ : K)
    (d : Q→ℝ) (D : Continuous d) (pos : ∀ x∈O,0<d x)
    (A : ActualFillingOriginalInteriorAndTerminalCharts (fun x : K=>d x.val) Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (start : ∀ p (q : K),0<d q.val→q.val∈(extChartAt CutModel p).source→q∈(A.core p).source)
    (reads : ∀ p (q : K),q∈(A.core p).source→
      q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
    (sign : Bool) :
    let a : K→ℝ := fun q=>d q.val
    let X := ActualFillingDouble a
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace a
    ∃ P : OpenPartialHomeomorph Q X,
      P.source=O ∧ (∀ q (Q : q∈O),P q=actualFillingDoubleIncl a sign ⟨q,OK Q⟩) ∧
      (∀ y,P.symm y=y.val.2.val) ∧
      ContMDiffOn CutModel CutModel ∞ P P.source ∧ ContMDiffOn CutModel CutModel ∞ P.symm P.target ∧
      ∀ p q,q∈O→q∈(extChartAt CutModel p).source→
        let c := C.chart (.inl (sign,p))
        P q∈c.source ∧ (fun u=>c (P u))=ᶠ[𝓝 q] (extChartAt CutModel p) ∧
          (fun v=>(extChartAt CutModel p) (P.symm v))=ᶠ[𝓝 (P q)] c := by
  classical
  intro a X C inst
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold a
  obtain ⟨P,hP,_,HP,HQ,_⟩ := c30rTod5_each_actual_sign_embeds_the_whole_unchanged_open_original_core_with_its_exact_projection
    K O Oo OK x₀ d D pos sign
  have CMax (p : Q) : C.chart (.inl (sign,p))∈IsManifold.maximalAtlas CutModel ∞ X :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨.inl (sign,p),rfl⟩
  have first (p q : Q) (QO : q∈O) (Qe : q∈(extChartAt CutModel p).source) :
      let c := C.chart (.inl (sign,p))
      P q∈c.source ∧ (fun u=>c (P u))=ᶠ[𝓝 q] (extChartAt CutModel p) := by
    intro c
    have ps : q∈P.source := hP.symm ▸ QO
    let i : ActualFillingWrittenDoubleIndex Q T := .inl (sign,p)
    have hit (q : Q) (QO : q∈O) (Qe : q∈(extChartAt CutModel p).source) :
        P q∈c.source ∧ c (P q)=(extChartAt CutModel p) q := by
      let y : K := ⟨q,OK QO⟩
      have core : y∈(A.core p).source := start p y (pos q QO) Qe
      have h := A.originalChartReadsSameCopyAndExactJoin.1 sign p y core
      rw [HP q QO]
      refine ⟨?_,?_⟩
      · change actualFillingDoubleIncl a sign y∈(A.closedWrittenDoubleCover.repackNativeChart L i).source
        rw [A.closedWrittenDoubleCover.repackNativeChart_source L i]
        exact h.1
      · change L (A.writtenDoubleChart i (actualFillingDoubleIncl a sign y))=(extChartAt CutModel p) q
        rw [h.2]
        exact (reads p y core).2
    refine ⟨(hit q QO Qe).1,?_⟩
    filter_upwards [(Oo.inter (isOpen_extChartAt_source p)).eventually_mem ⟨QO,Qe⟩] with y Y
    exact (hit y Y.1 Y.2).2
  have both (p q : Q) (QO : q∈O) (Qe : q∈(extChartAt CutModel p).source) :
      let c := C.chart (.inl (sign,p))
      P q∈c.source ∧ (fun u=>c (P u))=ᶠ[𝓝 q] (extChartAt CutModel p) ∧
          (fun v=>(extChartAt CutModel p) (P.symm v))=ᶠ[𝓝 (P q)] c := by
    intro c
    obtain ⟨pc,E⟩ := first p q QO Qe
    have ps : q∈P.source := hP.symm ▸ QO
    have pt : P q∈P.target := P.map_source ps
    have G : P.symm (P q)=q := P.left_inv ps
    have ne := (P.symm.continuousAt pt).tendsto.eventually
      (show ∀ᶠ w in 𝓝 (P.symm (P q)),c (P w)=(extChartAt CutModel p) w by rwa [G])
    refine ⟨pc,E,?_⟩
    filter_upwards [ne,P.open_target.eventually_mem pt] with y Z W
    exact Z.symm.trans (congrArg c (P.right_inv W))
  refine ⟨P,hP,HP,HQ,?_,?_,both⟩
  · intro q Qs
    have QO : q∈O := hP ▸ Qs
    let c := C.chart (.inl (sign,q))
    let e := extChartAt CutModel q
    have Qe : q∈e.source := mem_extChartAt_source q
    obtain ⟨Cq,E⟩ := first q q QO Qe
    have he : ContMDiffAt CutModel CutModel ∞ e q :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using Qe)
    have hc : ContMDiffAt CutModel CutModel ∞ c.symm (e q) := by
      rw [←E.self_of_nhds]
      exact contMDiffAt_symm_of_mem_maximalAtlas (CMax q) (c.map_source Cq)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hc.comp q he).congr_of_eventuallyEq
    filter_upwards [E,(P.continuousAt Qs).tendsto.eventually (c.open_source.mem_nhds Cq)] with y Ey Cy
    change P y=c.symm (e y)
    rw [←Ey,c.left_inv Cy]
  · intro y Y
    let q := P.symm y
    let c := C.chart (.inl (sign,q))
    let e := extChartAt CutModel q
    have qs : q∈P.source := P.symm.map_source Y
    have qO : q∈O := hP ▸ qs
    have Qe : q∈e.source := mem_extChartAt_source q
    obtain ⟨Cq,_,E⟩ := both q q qO Qe
    have yq : P q=y := P.right_inv Y
    have cy : y∈c.source := yq ▸ Cq
    have G : (fun v=>e (P.symm v))=ᶠ[𝓝 y] c := yq ▸ E
    have einv : ContMDiffAt CutModel CutModel ∞ e.symm (c y) := by
      rw [←G.self_of_nhds]
      exact (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt
        (isOpen_extChartAt_target q |>.mem_nhds (e.map_source Qe))
    have csm : ContMDiffAt CutModel CutModel ∞ c y := contMDiffAt_of_mem_maximalAtlas (CMax q) cy
    apply ContMDiffAt.contMDiffWithinAt
    apply (einv.comp y csm).congr_of_eventuallyEq
    filter_upwards [G,(P.symm.continuousAt Y).tendsto.eventually ((isOpen_extChartAt_source q).mem_nhds Qe)] with w W S
    change P.symm w=e.symm (c w)
    rw [←W,e.left_inv S]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies
