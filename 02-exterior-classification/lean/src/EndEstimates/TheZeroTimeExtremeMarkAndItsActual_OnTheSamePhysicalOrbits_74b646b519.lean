import C30RTod6TheSameFixedAlphaRoofHasItsFullSubcriticalJetsOnEveryPrescribedCompactPositiveRatioAndAngularChart
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "CI" => RModel.prod I₂

/-- The actual upper and lower height identities on the same open half
cylinder are inverse maps *on that cylinder*. Thus every real orbit mark
has its one normalized fixed-alpha coordinate throughout the whole end. -/
theorem c30rTod6_the_same_original_roof_and_its_two_true_angle_reads_give_one_smooth_bijective_fixed_alpha_end_chart
   {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
   (P:StationaryFlow C)(Φ:C×ℝ→C)(b:ℝ)(f h:ℝ×C→ℝ)
   (ps:ContMDiff CI I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
   (ws:ContMDiff ((𝓘(ℝ,Ω)).prod RModel) I₂ ∞ Φ)(w0:∀x,Φ (x,0)=x)
   (wadd:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) :
   let Z:=Ioi b×ˢ(univ:Set C)
   let r:=fun z:ℝ×C=>Real.exp (-z.1)
   let A:=fun z:ℝ×C=>(z.1,Φ (P.eval (f z) z.2,r z*f z))
   let B:=fun z:ℝ×C=>(z.1,P.eval (-h z) (Φ (z.2,-(r z*h z))))
   ContMDiffOn CI RModel ∞ f Z → ContMDiffOn CI RModel ∞ h Z →
   EqOn (h∘A) f Z → EqOn (f∘B) h Z →
   ∃g:OpenPartialHomeomorph (ℝ×C) (ℝ×C),
     g.source=Z ∧ g.target=Z ∧ (g:ℝ×C→ℝ×C)=A ∧ (g.symm:ℝ×C→ℝ×C)=B ∧
     ContMDiffOn CI CI ∞ g g.source ∧ ContMDiffOn CI CI ∞ g.symm g.target ∧
     EqOn (h∘g) f Z ∧ EqOn (f∘g.symm) h Z := by
  intro Z r A B fs hs forward back
  have zo:IsOpen Z:=isOpen_Ioi.prod isOpen_univ
  have rs:ContMDiff CI RModel ∞ r:=
    (contMDiff_iff_contDiff.mpr Real.contDiff_exp).comp contMDiff_fst.neg
  have ac:ContMDiffOn CI CI ∞ A Z:=
    contMDiff_fst.contMDiffOn.prodMk (ws.comp_contMDiffOn
      ((ps.comp_contMDiffOn (fs.prodMk contMDiff_snd.contMDiffOn)).prodMk (rs.contMDiffOn.mul fs)))
  have bc:ContMDiffOn CI CI ∞ B Z:=
    contMDiff_fst.contMDiffOn.prodMk (ps.comp_contMDiffOn
      (hs.neg.prodMk (ws.comp_contMDiffOn (contMDiff_snd.contMDiffOn.prodMk (rs.contMDiffOn.mul hs).neg))))
  have ab (z:ℝ×C)(hz:z∈Z): B (A z)=z := by
    have hA : h (A z)=f z:=forward hz
    apply Prod.ext
    · rfl
    · change P.eval (-h (A z)) (Φ ((A z).2,-(r (A z)*h (A z))))=_
      rw [hA]
      change P.eval (-f z) (Φ (Φ (P.eval (f z) z.2,r z*f z),-(r z*f z)))=z.2
      rw [←wadd,add_neg_cancel,w0,←P.add]
      simp [P.zero]
  have ba (z:ℝ×C)(hz:z∈Z): A (B z)=z := by
    have fB : f (B z)=h z:=back hz
    apply Prod.ext
    · rfl
    · change Φ (P.eval (f (B z)) (B z).2,r (B z)*f (B z))=_
      rw [fB]
      change Φ (P.eval (h z) (P.eval (-h z) (Φ (z.2,-(r z*h z)))),r z*h z)=z.2
      rw [←P.add]
      simp only [add_neg_cancel,neg_add_cancel,P.zero]
      rw [←wadd,neg_add_cancel,w0]
  let g:OpenPartialHomeomorph (ℝ×C) (ℝ×C):={
    toFun:=A
    invFun:=B
    source:=Z
    target:=Z
    map_source':=fun z hz=>⟨hz.1,mem_univ _⟩
    map_target':=fun z hz=>⟨hz.1,mem_univ _⟩
    left_inv':=ab
    right_inv':=ba
    open_source:=zo
    open_target:=zo
    continuousOn_toFun:=ac.continuousOn
    continuousOn_invFun:=bc.continuousOn }
  exact ⟨g,rfl,rfl,rfl,rfl,ac,bc,forward,back⟩


/-- Both the zero-time chart and the true graph chart cover precisely the
same set of physical orbits and the same half cylinder. Their inverse
angular labels differ by the already measured graph, not by a new mark. -/
theorem c30rTod6_the_actual_zero_time_end_chart_and_its_same_fixed_alpha_relabel_cover_identical_physical_orbits_and_read_the_same_roof
    {Q C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    [TopologicalSpace Q][ChartedSpace SpaceModel Q]
    (e:OpenPartialHomeomorph Q (ℝ×C))(b:ℝ)(g:OpenPartialHomeomorph (ℝ×C) (ℝ×C))
    (f h:ℝ×C→ℝ)
    (ef:ContMDiffOn CutModel CI ∞ e e.source)(ei:ContMDiffOn CI CutModel ∞ e.symm e.target):
    let Z:=Ioi b×ˢ(univ:Set C)
    Z⊆e.target → g.source=Z → g.target=Z →
    ContMDiffOn CI CI ∞ g g.source → ContMDiffOn CI CI ∞ g.symm g.target →
    EqOn (h∘g) f Z →
    ∃ k l:OpenPartialHomeomorph Q (ℝ×C),
     k.target=Z ∧ l.target=Z ∧ l.source=k.source ∧
     (k:Q→ℝ×C)=(e:Q→ℝ×C) ∧ (k.symm:ℝ×C→Q)=(e.symm:ℝ×C→Q) ∧
     (l:Q→ℝ×C)=g∘e ∧ (l.symm:ℝ×C→Q)=e.symm∘g.symm ∧
     k.source=e.source∩e ⁻¹' Z ∧
     ContMDiffOn CutModel CI ∞ k k.source ∧ ContMDiffOn CI CutModel ∞ k.symm k.target ∧
     ContMDiffOn CutModel CI ∞ l l.source ∧ ContMDiffOn CI CutModel ∞ l.symm l.target ∧
     ∀q∈l.source,h (l q)=f (e q) := by
  intro Z room gs gt gf gi paid
  let idZ:=OpenPartialHomeomorph.ofSet Z (isOpen_Ioi.prod isOpen_univ)
  let k:=e.trans idZ
  let l:=e.trans g
  have kt:k.target=Z:=by
    ext x
    change (x∈Z ∧ x∈e.target) ↔ x∈Z
    exact ⟨And.left,fun hx=>⟨hx,room hx⟩⟩
  have lt:l.target=Z:=by
    ext x
    change (x∈g.target ∧ g.symm x∈e.target) ↔ x∈Z
    rw [←gt]
    exact ⟨And.left,fun hx=>⟨hx,room (gs ▸ g.map_target hx)⟩⟩
  have src:l.source=k.source:=by
    change e.source∩e ⁻¹' g.source=e.source∩e ⁻¹' Z
    rw [gs]
  have kf:ContMDiffOn CutModel CI ∞ k k.source:=ef.mono (fun _ hx=>hx.1)
  have ki:ContMDiffOn CI CutModel ∞ k.symm k.target:=ei.mono (fun _ hx=>hx.2)
  have lf:ContMDiffOn CutModel CI ∞ l l.source:=gf.comp (ef.mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
  have li:ContMDiffOn CI CutModel ∞ l.symm l.target:=ei.comp (gi.mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
  refine ⟨k,l,kt,lt,src,rfl,rfl,rfl,rfl,rfl,kf,ki,lf,li,?_⟩
  intro q hq
  exact paid (gs ▸ hq.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_roof_and_its_two_true_angle_reads_give_one_smooth_bijective_fixed_alpha_end_chart
#print axioms EMClassification.Tod4.c30rTod6_the_actual_zero_time_end_chart_and_its_same_fixed_alpha_relabel_cover_identical_physical_orbits_and_read_the_same_roof
