import C30RSeatEndsActualSmoothSignedGaussianChart
import C30RSeatEndsNativeAngleInverse
import C30RSeatEndsOneOrdinaryPhysicalAreaAndSmoothReference
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section

/-- Undo both original angular and spacetime charts throughout one genuine
open neighbourhood. Both smooth directions belong to the very same open
partial homeomorphism and the forward map agrees with the physical Exp
throughout its source. -/
theorem native_ordinary_four_dimensional_smooth_written_room_gives_the_same_actual_material_immersion_with_a_smooth_two_sided_inverse_on_an_open_spacetime_neighbourhood
    {M C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
    [TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (J:ℝ×(ℝ×C)→M)(u:ℝ×(ℝ×C))(p:M):
    let E:=ℝ×(ℝ×(ℝ×ℝ));let I:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))
    let c:=chartAt (ℝ×ℝ) u.2.2;let f:=OpenPartialHomeomorph.refl ℝ;let a:=f.prod (f.prod c);let h:=chartAt SpaceTimeModel p;let F:=fun x:E=>h (J (a.symm x))
    (∃(G:OpenPartialHomeomorph E SpaceTimeModel)(O:Set E),IsOpen O ∧ a u∈O ∧ O⊆G.source ∧ EqOn F G O ∧
        ∀x∈O,J (a.symm x)∈h.source ∧ ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ G.symm (F x))→
    ∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,u∈B.source ∧ EqOn J B B.source ∧
      ∀z∈B.source,ContMDiffAt I STModel ∞ J z ∧ ContMDiffAt STModel I ∞ B.symm (J z):=by
  intro E I c f a h F
  rintro ⟨G,O,openO,au,go,eq,smooth⟩
  let K:=a.trans (G.trans h.symm)
  let U:=a.source ∩ a ⁻¹' O
  have op:IsOpen U:=a.continuousOn.isOpen_inter_preimage a.open_source openO
  have own(z)(hz:z∈U):G (a z)=h (J z):=(eq hz.2).symm.trans (congrArg (fun k=>h (J k)) (a.left_inv hz.1))
  have seen(z)(hz:z∈U):J z∈h.source:=by
    have mm: J (a.symm (a z))∈h.source:=(smooth _ hz.2).1
    rwa [a.left_inv hz.1] at mm
  have ku:U⊆K.source:=by
    intro z hz
    refine ⟨hz.1,go hz.2,?_⟩
    change G (a z)∈h.target
    rw [own _ hz];exact h.map_source (seen _ hz)
  let B:=K.restr U
  have centre:u∈U:=⟨⟨trivial,trivial,mem_chart_source (ℝ×ℝ) u.2.2⟩,au⟩
  have bs:B.source=K.source∩U:=K.restr_source' _ op
  have same:EqOn J B B.source:=by
    intro z hz
    have inU:z∈U:=(bs ▸ hz).2
    change J z=h.symm (G (a z));rw [own _ inU,h.left_inv (seen _ inU)]
  refine ⟨B,bs.symm ▸ ⟨ku centre,centre⟩,same,?_⟩
  intro z hz
  have inU:z∈U:=(bs ▸ hz).2
  have xA:=a.map_source inU.1
  have gs:=go inU.2
  have tg:=h.map_source (seen z inU)
  have wz:G (a z)=h (J z):=own z inU
  have fz:F (a z)=h (J z):=(eq inU.2).trans wz
  have cz:z.2.2∈c.source:=inU.1.2.2
  have cx:=c.map_source cz
  let Gc:=𝓘(ℝ,ℝ×ℝ)
  have cs:ContMDiffAt Gc Gc ∞ c z.2.2:=(contMDiffOn_chart (I:=Gc) (x:=u.2.2)).contMDiffAt (c.open_source.mem_nhds cz)
  have ci:ContMDiffAt Gc Gc ∞ c.symm (c z.2.2):=(contMDiffOn_chart_symm (I:=Gc) (x:=u.2.2)).contMDiffAt (c.open_target.mem_nhds cx)
  have af:ContMDiffAt I RModel ∞ (fun v:ℝ×(ℝ×C)=>v.2.1) z:=contMDiffAt_fst.comp z contMDiffAt_snd
  have ac:ContMDiffAt I Gc ∞ (fun v:ℝ×(ℝ×C)=>v.2.2) z:=contMDiffAt_snd.comp z contMDiffAt_snd
  have sa:ContMDiffAt I 𝓘(ℝ,E) ∞ a z:=by
    have col:ContMDiffAt I Gc ∞ (fun w:ℝ×(ℝ×C)=>c w.2.2) z:=cs.comp (f:=fun v:ℝ×(ℝ×C)=>v.2.2) z ac
    have two:ContMDiffAt I 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ (fun w:ℝ×(ℝ×C)=>(w.2.1,c w.2.2)) z:=(contMDiffAt_prod_module_iff _).mpr ⟨af,col⟩
    change ContMDiffAt I 𝓘(ℝ,E) ∞ (fun w:ℝ×(ℝ×C)=>(w.1,w.2.1,c w.2.2)) z
    apply (contMDiffAt_prod_module_iff _).mpr
    exact ⟨contMDiffAt_fst,two⟩
  have p₁:ContMDiffAt 𝓘(ℝ,E) RModel ∞ (fun v:E=>v.1) (a z):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have p₂:ContMDiffAt 𝓘(ℝ,E) RModel ∞ (fun v:E=>v.2.1) (a z):=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.comp _ contDiffAt_snd)
  have p₃:ContMDiffAt 𝓘(ℝ,E) Gc ∞ (fun v:E=>v.2.2) (a z):=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd.comp _ contDiffAt_snd)
  have ia:ContMDiffAt 𝓘(ℝ,E) I ∞ a.symm (a z):=p₁.prodMk (p₂.prodMk (ci.comp (a z) p₃))
  have ih:ContMDiffAt STModel STModel ∞ h.symm (h (J z)):=(contMDiffOn_chart_symm (I:=STModel) (x:=p)).contMDiffAt (h.open_target.mem_nhds tg)
  have sh:ContMDiffAt STModel STModel ∞ h (J z):=(contMDiffOn_chart (I:=STModel) (x:=p)).contMDiffAt (h.open_source.mem_nhds (seen _ inU))
  have gf:G=ᶠ[𝓝 (a z)] F:=by filter_upwards [openO.mem_nhds inU.2] with x hx;exact (eq hx).symm
  have sg:ContMDiffAt 𝓘(ℝ,E) STModel ∞ G (a z):=((smooth _ inU.2).2.1.congr_of_eventuallyEq gf).contMDiffAt
  have ig:ContMDiffAt STModel 𝓘(ℝ,E) ∞ G.symm (h (J z)):=fz ▸ (smooth _ inU.2).2.2.contMDiffAt
  have ja:ContMDiffAt I STModel ∞ (fun z=>h.symm (G (a z))) z:=
    ((show ContMDiffAt STModel STModel ∞ h.symm (G (a z)) from wz.symm ▸ ih).comp z (sg.comp z sa))
  have locals:J=ᶠ[𝓝 z] (fun z=>h.symm (G (a z))):=by
    filter_upwards [op.mem_nhds inU] with v hU;rw [own _ hU,h.left_inv (seen _ hU)]
  have li:G.symm (h (J z))=a z:=wz ▸ G.left_inv gs
  have back:ContMDiffAt STModel I ∞ (fun k=>a.symm (G.symm (h k))) (J z):=
    (show ContMDiffAt 𝓘(ℝ,E) I ∞ a.symm (G.symm (h (J z))) from li.symm ▸ ia).comp (J z) (ig.comp (J z) sh)
  exact ⟨ja.congr_of_eventuallyEq locals,back⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.native_ordinary_four_dimensional_smooth_written_room_gives_the_same_actual_material_immersion_with_a_smooth_two_sided_inverse_on_an_open_spacetime_neighbourhood
