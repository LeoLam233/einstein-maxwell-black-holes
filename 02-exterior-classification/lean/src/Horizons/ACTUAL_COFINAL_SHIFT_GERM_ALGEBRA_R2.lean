import TOD6_HORIZON_ACTUAL_ONE_SIDED_PHASE_TAIL_COMPACT
import TOD6_HORIZON_ONE_SIDED_ACTUAL_LOCAL_TAIL_SHIFT

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

/-- A short original shift is represented by one continuous map
on a genuine open neighborhood and agrees on cofinal visits of
the *same* actual one-sided curve in that room. -/
def HorizonActualCofinalShift (c : ℝ → Y) (s : ℝ) (x y : Y) : Prop :=
  ∃ (P : Y → Y) (U : Set Y), P x = y ∧ IsOpen U ∧ x ∈ U ∧ ContinuousOn P U ∧
    ∃ a : ℝ, ∀ t ≥ a, c t ∈ U → P (c t) = c (t+s)

theorem HorizonActualCofinalShift.zero (c : ℝ → Y) (x : Y) :
    HorizonActualCofinalShift c 0 x x := by
  exact ⟨id,univ,rfl,isOpen_univ,mem_univ _,continuous_id.continuousOn,0,fun _ _ _ => by simp⟩

theorem HorizonActualCofinalShift.add {c : ℝ → Y} {r s : ℝ} {x y z : Y}
    (f : HorizonActualCofinalShift c r x y) (g : HorizonActualCofinalShift c s y z) :
    HorizonActualCofinalShift c (r+s) x z := by
  obtain ⟨P,U,hP,hU,hxU,hPc,a,hP'⟩ := f
  obtain ⟨Q,V,hQ,hV,hyV,hQc,b,hQ'⟩ := g
  let W := U ∩ (P ⁻¹' V)
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem (hU.mem_nhds hw.1)
      ((hPc.continuousAt (hU.mem_nhds hw.1)).preimage_mem_nhds (hV.mem_nhds hw.2))
  have hxW : x ∈ W := ⟨hxU,by simpa only [mem_preimage,hP] using hyV⟩
  have hCC : ContinuousOn (Q ∘ P) W :=
    hQc.comp (hPc.mono inter_subset_left) (fun _ h => h.2)
  refine ⟨Q ∘ P,W,by simp only [comp_apply,hP,hQ],hW,hxW,hCC,max a (b-r),?_⟩
  intro t ht hv
  have he := hP' t ((le_max_left _ _).trans ht) hv.1
  have htv : c (t+r) ∈ V := he ▸ hv.2
  have hb : b ≤ t+r := sub_le_iff_le_add.mp ((le_max_right _ _).trans ht)
  simp only [comp_apply,he,hQ' (t+r) hb htv,add_assoc]

theorem HorizonActualCofinalShift.maps_tail {c : ℝ → Y} {s : ℝ} {x y : Y}
    (h : HorizonActualCofinalShift c s x y)
    (hx : x ∈ horizonActualOneSidedPhaseTail c) :
    y ∈ horizonActualOneSidedPhaseTail c := by
  obtain ⟨P,U,hP,hU,hxU,hPc,a,hEq⟩ := h
  exact hP ▸ horizon_one_sided_tail_local_shift c P U (hU.mem_nhds hxU) (hPc x hxU) s a hEq hx

theorem HorizonActualCofinalShift.unique [T2Space Y]
    {c : ℝ → Y} {s : ℝ} {x y z : Y}
    (hx : x ∈ horizonActualOneSidedPhaseTail c)
    (f : HorizonActualCofinalShift c s x y) (g : HorizonActualCofinalShift c s x z) :
    y = z := by
  obtain ⟨P,U,hP,hU,hxU,hPc,a,hP'⟩ := f
  obtain ⟨Q,V,hQ,hV,hxV,hQc,b,hQ'⟩ := g
  have hQeq : P x = Q x := by
    by_contra hn
    obtain ⟨A,B,hA,hB,hPA,hQB,hAB⟩ := t2_separation hn
    have hNA := (hPc.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds (hA.mem_nhds hPA)
    have hNB := (hQc.continuousAt (hV.mem_nhds hxV)).preimage_mem_nhds (hB.mem_nhds hQB)
    have hW := inter_mem (inter_mem (hU.mem_nhds hxU) (hV.mem_nhds hxV)) (inter_mem hNA hNB)
    have hX : x ∈ closure (c '' Ici (max a b)) := mem_iInter.mp hx _
    obtain ⟨w,hw,hxW⟩ := (mem_closure_iff_nhds.mp hX) _ hW
    obtain ⟨t,ht,rfl⟩ := hxW
    have hp := hP' t ((le_max_left a b).trans ht) hw.1.1
    have hq := hQ' t ((le_max_right a b).trans ht) hw.1.2
    have hPt : P (c t) ∈ A := hw.2.1
    have hQt : Q (c t) ∈ B := hw.2.2
    rw [hp] at hPt
    rw [hq] at hQt
    exact Set.disjoint_left.mp hAB hPt hQt
  exact hP.symm.trans (hQeq.trans hQ)

end
end EMClassification
#print axioms EMClassification.HorizonActualCofinalShift.add
#print axioms EMClassification.HorizonActualCofinalShift.maps_tail
#print axioms EMClassification.HorizonActualCofinalShift.unique
