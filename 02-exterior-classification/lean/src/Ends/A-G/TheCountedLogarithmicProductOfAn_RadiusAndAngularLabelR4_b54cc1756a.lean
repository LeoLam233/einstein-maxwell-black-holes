import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The *same* actual unit-counted logarithmic product agrees, on a full
open neighbourhood, with the smooth material inverse followed by minus
log of the old radius. The angular coordinate is unchanged. No smoothness
of a merely topological collar, and no equality of separately chosen
product presentations, is used. -/
theorem the_counted_original_logarithmic_radius_and_angle_are_exactly_the_two_smooth_coordinates_of_this_material_reference_at_every_covered_point
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    [ChartedSpace (ℝ×ℝ) ↥c.val](t:ℝ)
    (G:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (target:G.target=Ioi (-Real.log t)×ˢuniv)
    (mat:∀s,-Real.log t<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),
      r.val=Real.exp (-s) ∧ G.symm (s,y)=D.b (r,y))
    (s:ℝ)(hs:-Real.log t<s)(y:↥c.val)
    (B:OpenPartialHomeomorph (ℝ×↥c.val) (OrbitSpace H.flow H.outside)):
    letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let A:=RModel.prod 𝓘(ℝ,ℝ×ℝ)
    let z:ℝ×↥c.val:=(s,y);let x:ℝ×↥c.val:=(Real.exp (-s),y)
    x∈B.source→(∀w∈B.source,∃r:↥(Ioo (0:ℝ) D.a),r.val=w.1 ∧ B w=D.b (r,w.2))→
    ContMDiffAt A CutModel ∞ B x→ContMDiffAt CutModel A ∞ B.symm (B x)→
    B x=G.symm z ∧ ContMDiffAt A CutModel ∞ G.symm z ∧ ContMDiffAt CutModel A ∞ G (G.symm z) ∧
    (∀ᶠ z' in 𝓝 z,G.symm z'=B (Real.exp (-z'.1),z'.2)) ∧
    (∀ᶠ p in 𝓝 (G.symm z),G p=(-Real.log (B.symm p).1,(B.symm p).2)):=by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro A z x bx reads smoothB smoothInv
  let C:=↥c.val
  let E:ℝ×C→ℝ×C:=fun w=>(Real.exp (-w.1),w.2)
  let L:ℝ×C→ℝ×C:=fun w=>(-Real.log w.1,w.2)
  have cx:∀w:ℝ×C,L (E w)=w:=by rintro ⟨a,b⟩;simp [L,E,Real.log_exp]
  have Econt:Continuous E:=(Real.continuous_exp.comp continuous_fst.neg).prodMk continuous_snd
  have rz:z∈G.target:=by rw [target];exact ⟨hs,mem_univ y⟩
  have agree(w:ℝ×C)(hw:w∈G.target)(bw:E w∈B.source):G.symm w=B (E w):=by
    have lt:-Real.log t<w.1:=by rw [target] at hw;exact hw.1
    obtain ⟨r,hr,one⟩:=mat w.1 lt w.2
    obtain ⟨r',hr',two⟩:=reads (E w) bw
    have idr:r=r':=Subtype.ext (hr.trans hr'.symm)
    have pair : (r,w.2)=(r',(E w).2) := Prod.ext idr rfl
    exact one.trans ((congrArg D.b pair).trans two.symm)
  have hit:B x=G.symm z:=(agree z rz bx).symm
  have near:G.symm=ᶠ[𝓝 z]B∘E:=by
    filter_upwards [G.open_target.mem_nhds rz,Econt.continuousAt.preimage_mem_nhds (B.open_source.mem_nhds bx)] with w hw bw
    exact agree w hw bw
  have actual:G.symm z∈G.source:=G.map_target rz
  have arrive:Tendsto G (𝓝 (G.symm z)) (𝓝 z):=by simpa only [G.right_inv rz] using (G.continuousAt actual).tendsto
  have back:G=ᶠ[𝓝 (G.symm z)]L∘B.symm:=by
    filter_upwards [G.open_source.mem_nhds actual,arrive (Econt.continuousAt.preimage_mem_nhds (B.open_source.mem_nhds bx))] with q qg qb
    have same:q=B (E (G q)):=(G.left_inv qg).symm.trans (agree (G q) (G.map_source qg) qb)
    have bb:B.symm q=E (G q):=(congrArg B.symm same).trans (B.left_inv qb)
    exact ((congrArg L bb).trans (cx (G q))).symm
  have Ereg:ContMDiffAt A A ∞ E z:=by
    have h:ContMDiffAt RModel RModel ∞ Real.exp (-z.1):=contMDiffAt_iff_contDiffAt.mpr Real.contDiff_exp.contDiffAt
    have f₁:ContMDiffAt A RModel ∞ (Prod.fst:ℝ×C→ℝ) z:=contMDiffAt_fst
    have f₂:ContMDiffAt A 𝓘(ℝ,ℝ×ℝ) ∞ (Prod.snd:ℝ×C→C) z:=contMDiffAt_snd
    exact (h.comp z f₁.neg).prodMk f₂
  have Lreg:ContMDiffAt A A ∞ L x:=by
    have pos:0<x.1:=Real.exp_pos _
    have h:ContMDiffAt RModel RModel ∞ Real.log x.1:=contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr pos.ne')
    have f₁:ContMDiffAt A RModel ∞ (Prod.fst:ℝ×C→ℝ) x:=contMDiffAt_fst
    have f₂:ContMDiffAt A 𝓘(ℝ,ℝ×ℝ) ∞ (Prod.snd:ℝ×C→C) x:=contMDiffAt_snd
    exact (h.comp x f₁).neg.prodMk f₂
  have atX:B.symm (G.symm z)=x:=by rw [←hit];exact B.left_inv bx
  have i:ContMDiffAt CutModel A ∞ B.symm (G.symm z):=by rw [←hit];exact smoothInv
  have lr:ContMDiffAt A A ∞ L (B.symm (G.symm z)):=by rw [atX];exact Lreg
  exact ⟨hit,(smoothB.comp z Ereg).congr_of_eventuallyEq near,(lr.comp _ i).congr_of_eventuallyEq back,near,back⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_counted_original_logarithmic_radius_and_angle_are_exactly_the_two_smooth_coordinates_of_this_material_reference_at_every_covered_point
