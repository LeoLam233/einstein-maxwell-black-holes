import C30RSeatEndsEveryActualReferenceFromTheOriginalMixedSectionHasGloballyClosedDeepTailsAndItsOwnCompactPhysicalAnnuliBeforeCountingR2
import C30RSeatEndsTheUnitOriginalReferenceCountProducesItsOwnMutuallyDisjointPhysicalOpenEndChartsAndOneCompactQuotientCoreR3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This is the old orbit-space product written in its inward log radius,
not an independently parametrized end. Its inverse still reads the same
zero-time material reference at radius exp(-s). Thus both the closed
tail in the whole Q and the connected open tail belong to that chosen
physical label, without invoking a different choice of section. -/
theorem the_original_unit_counted_zero_time_reference_has_a_logarithmic_product_on_the_very_same_open_source_with_the_literal_old_physical_inverse_and_genuine_deep_closed_tails
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    (t:ℝ)(tp:0<t)(ta:t<D.a)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (tar:e.target=Ioo (0:ℝ) t ×ˢ univ)
    (mat:∀r:↥(Ioo (0:ℝ) D.a),r.val<t→∀y:↥c.val,e.symm (r.val,y)=D.b (r,y)):
    ∃I:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val),
    I.source=e.source ∧ I.target=Ioi (-Real.log t) ×ˢ univ ∧
    (∀q∈I.source,I q=(-Real.log (e q).1,(e q).2)) ∧
    (∀s (hs: -Real.log t<s) (y:↥c.val),∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s) ∧ I.symm (s,y)=D.b (r,y)) ∧
    (∀a, -Real.log t<a →
      IsClosed {q | q∈I.source ∧ a≤(I q).1} ∧
      IsConnected {q | q∈I.source ∧ a<(I q).1} ∧ IsOpen {q | q∈I.source ∧ a<(I q).1} ∧
      {q | q∈I.source ∧ a≤(I q).1}=D.b '' {z | z.1.val≤Real.exp (-a)} ∧
      {q | q∈I.source ∧ a<(I q).1}=D.b '' {z | z.1.val<Real.exp (-a)}) := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  let B:Set (ℝ×↥c.val):=Ioi (-Real.log t) ×ˢ univ
  have bound {q:Q}(h:q∈e.source):0<(e q).1 ∧ (e q).1<t:=by
    have tz:=e.map_source h
    rw [tar] at tz
    exact tz.1
  have small {a:ℝ}(h:-Real.log t<a):Real.exp (-a)<t:=
    (Real.lt_log_iff_exp_lt tp).mp (by linarith)
  let f:Q→ℝ×↥c.val:=fun q=>(-Real.log (e q).1,(e q).2)
  let k:ℝ×↥c.val→ℝ×↥c.val:=fun w=>(Real.exp (-w.1),w.2)
  have kt {w:ℝ×↥c.val}(h:w∈B):k w∈e.target:=by
    rw [tar];exact ⟨⟨Real.exp_pos _,small h.1⟩,mem_univ _⟩
  have kc:Continuous k:=(Real.continuous_exp.comp continuous_fst.neg).prodMk continuous_snd
  let I:OpenPartialHomeomorph Q (ℝ×↥c.val):={
    toFun:=f, invFun:=fun w=>e.symm (k w), source:=e.source, target:=B
    map_source' q h:=⟨neg_lt_neg (Real.log_lt_log (bound h).1 (bound h).2),mem_univ _⟩
    map_target' w h:=e.map_target (kt h)
    left_inv' q h:=by
      change e.symm (Real.exp (- -Real.log (e q).1),(e q).2)=q
      rw [neg_neg,Real.exp_log (bound h).1];exact e.left_inv h
    right_inv' w h:=by
      change (-Real.log (e (e.symm (k w))).1,(e (e.symm (k w))).2)=w
      rw [e.right_inv (kt h)];simp [k]
    open_source:=e.open_source, open_target:=isOpen_Ioi.prod isOpen_univ
    continuousOn_toFun:=by
      intro q h
      have ec:=e.continuousOn.continuousAt (e.open_source.mem_nhds h)
      have lg : ContinuousAt Real.log (e q).1 := Real.continuousAt_log (bound h).1.ne'
      have xf : ContinuousAt (fun x : Q => (e x).1) q := ec.fst
      have comp : ContinuousAt (fun x : Q => Real.log (e x).1) q :=
        ContinuousAt.comp_of_eq (g:=Real.log) (f:=fun x:Q=>(e x).1) lg xf rfl
      exact (comp.neg.prodMk ec.snd).continuousWithinAt
    continuousOn_invFun:=e.symm.continuousOn.comp kc.continuousOn (fun _ h=>kt h) }
  have pr{r:↥(Ioo (0:ℝ) D.a)}(h:r.val<t)(y:↥c.val):
      D.b (r,y)∈e.source ∧ e (D.b (r,y))=(r.val,y):=by
    have it:(r.val,y)∈e.target:=by rw [tar];exact ⟨⟨r.property.1,h⟩,mem_univ _⟩
    rw [←mat r h y];exact ⟨e.map_target it,e.right_inv it⟩
  refine ⟨I,rfl,rfl,fun _ _=>rfl,?_,?_⟩
  · intro s hs y
    let r:↥(Ioo (0:ℝ) D.a):=⟨Real.exp (-s),Real.exp_pos _,(small hs).trans ta⟩
    exact ⟨r,rfl,mat r (small hs) y⟩
  · intro a ha
    have lt:=small ha
    have closedEq:{q | q∈I.source ∧ a≤(I q).1}=D.b '' {z | z.1.val≤Real.exp (-a)}:=by
      ext q;constructor
      · intro h
        have bu:=bound h.1
        let r:↥(Ioo (0:ℝ) D.a):=⟨(e q).1,bu.1,bu.2.trans ta⟩
        have h2:a≤ -Real.log (e q).1:=h.2
        exact ⟨(r,(e q).2),(Real.log_le_iff_le_exp bu.1).mp (by linarith), (mat r bu.2 (e q).2).symm.trans (e.left_inv h.1)⟩
      · rintro ⟨⟨r,y⟩,hr,rfl⟩
        have h:=pr (lt_of_le_of_lt hr lt) y
        refine ⟨h.1,?_⟩
        change a≤ -Real.log (e (D.b (r,y))).1
        rw [h.2]
        have hl:= (Real.log_le_iff_le_exp r.property.1).mpr hr
        change a≤ -Real.log r.val
        linarith
    have openEq:{q | q∈I.source ∧ a<(I q).1}=D.b '' {z | z.1.val<Real.exp (-a)}:=by
      ext q;constructor
      · intro h
        have bu:=bound h.1
        let r:↥(Ioo (0:ℝ) D.a):=⟨(e q).1,bu.1,bu.2.trans ta⟩
        have h2:a< -Real.log (e q).1:=h.2
        exact ⟨(r,(e q).2),(Real.log_lt_iff_lt_exp bu.1).mp (by linarith), (mat r bu.2 (e q).2).symm.trans (e.left_inv h.1)⟩
      · rintro ⟨⟨r,y⟩,hr,rfl⟩
        have h:=pr (lt_trans hr lt) y
        refine ⟨h.1,?_⟩
        change a< -Real.log (e (D.b (r,y))).1
        rw [h.2]
        have hl:=(Real.log_lt_iff_lt_exp r.property.1).mpr hr
        change a< -Real.log r.val
        linarith
    have C:=each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count D
    refine ⟨?_,?_,?_,closedEq,openEq⟩
    · rw [closedEq]; exact C.2.1 _ (Real.exp_pos _) (lt.trans ta)
    · rw [openEq]; exact (C.2.2 _ (Real.exp_pos _) (lt.trans ta)).1
    · rw [openEq]; exact (C.2.2 _ (Real.exp_pos _) (lt.trans ta)).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_unit_counted_zero_time_reference_has_a_logarithmic_product_on_the_very_same_open_source_with_the_literal_old_physical_inverse_and_genuine_deep_closed_tails
