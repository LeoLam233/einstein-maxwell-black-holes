import C30RSeatEndsActualSinglePositiveCollar
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
/-- Actual source coverage, not merely the existence of a thin graph contained in
a cut. Every sufficiently nearby point of the physical section is on that
very positive graph at an arbitrarily small radius, with its angle in the
prescribed neighborhood. The sign of the original exterior is used to
eliminate the wrong side, and genuine uniqueness in the material clock
eliminates every other nearby height. -/
theorem a_genuine_signed_spacetime_inverse_at_an_original_mark_and_uniqueness_in_the_true_material_clock_exhaust_every_nearby_point_of_the_physical_section_by_its_positive_recut
    {M C:Type*}[TopologicalSpace M][TopologicalSpace C]
    (D:Set M)(S:Set D)(J:ℝ×(ℝ×C)→M)(u:C→ℝ)(uc:Continuous u)(h:ℝ×C→ℝ)
    (ε d η:ℝ)(ep:0<ε)(dp:0<d)(hp:0<η)(j:↥(Ioo (0:ℝ) ε)→ℝ×C→D)
    (read:∀r w,(j r w).val=J (r.val,w))
    (cross:∀r:↥(Ioo (0:ℝ) ε),r.val<d→∀y:C,∀t:ℝ,|t-u y|<η→(j r (t,y)∈S↔t=h (r.val,y)))
    (y:C)(q:M)(edge:J (0,(u y,y))=q)
    (room:∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(u y,y))∈G.source ∧ J=ᶠ[𝓝 ((0:ℝ),(u y,y))]G)
    (side:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 (0,(u y,y)),J w∈D↔0<w.1):
    ∀O∈𝓝 y,∀a>0,∀ᶠ p:M in 𝓝 q,∀m:p∈D,(⟨p,m⟩:D)∈S→
      ∃r:↥(Ioo (0:ℝ) ε),r.val<a ∧ r.val<d ∧ ∃z∈O,(j r (h (r.val,z),z)).val=p:=by
  intro O oy a ap
  let w₀:=((0:ℝ),(u y,y))
  obtain ⟨G,gx,same⟩:=room
  have orig:G w₀=q:=same.self_of_nhds.symm.trans edge
  have atQ:q∈G.target:=orig ▸ G.map_source gx
  have rev:G.symm q=w₀:=by rw [←orig,G.left_inv gx]
  have inv:Tendsto G.symm (𝓝 q) (𝓝 w₀):=by rw [←rev];exact (G.symm.continuousAt atQ).tendsto
  have angle:Continuous (fun w:ℝ×(ℝ×C)=>w.2.2):=continuous_snd.comp continuous_snd
  have offset:Continuous (fun w:ℝ×(ℝ×C)=>|w.2.1-u w.2.2|):=((continuous_fst.comp continuous_snd).sub (uc.comp angle)).abs
  have offset0: |w₀.2.1-u w₀.2.2|<η:=by change |u y-u y|<η;simpa only [sub_self,abs_zero] using hp
  have ok:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 w₀,J w=G w ∧ (J w∈D↔0<w.1) ∧ w.1<ε ∧ w.1<d ∧ w.1<a ∧ w.2.2∈O ∧ |w.2.1-u w.2.2|<η:=by
    filter_upwards [same,side,continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds ep),
      continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds dp),continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds ap),
      angle.continuousAt.preimage_mem_nhds oy,offset.continuousAt.preimage_mem_nhds (Iio_mem_nhds offset0)] with w eq s we wd wa wo wh
    exact ⟨eq,s,we,wd,wa,wo,wh⟩
  filter_upwards [inv.eventually ok,G.open_target.mem_nhds atQ] with p hloc target
  intro m actual
  let w:=G.symm p
  obtain ⟨eq,s,we,wd,wa,angleO,wh⟩:=hloc
  have reached:J w=p:=eq.trans (G.right_inv target)
  have pos:0<w.1:=s.mp (show J w∈D by rw [reached];exact m)
  let r:↥(Ioo (0:ℝ) ε):=⟨w.1,pos,we⟩
  have sameP:j r w.2=⟨p,m⟩:=Subtype.ext ((read r w.2).trans reached)
  have cut:j r (w.2.1,w.2.2)∈S:=by rw [show (w.2.1,w.2.2)=w.2 from rfl,sameP];exact actual
  have clock:w.2.1=h (r.val,w.2.2):=(cross r wd w.2.2 w.2.1 wh).mp cut
  refine ⟨r,wa,wd,w.2.2,angleO,?_⟩
  rw [←clock]
  exact (read r w.2).trans reached
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_signed_spacetime_inverse_at_an_original_mark_and_uniqueness_in_the_true_material_clock_exhaust_every_nearby_point_of_the_physical_section_by_its_positive_recut
