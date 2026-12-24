import C30RSeatEndsTransportedMaterialImmersion
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The actual Killing isometry and the true angular isometry propagate
the full initial horizon Gram to every time on the reached sheet. In
particular the equality is bilinear on all three tangent components.
No null Raychaudhuri continuation theorem or ambient injectivity is used. -/
theorem the_same_material_spacetime_immersion_has_its_initial_physical_screen_metric_at_all_reached_times_from_the_actual_Killing_and_angular_isometries
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    {X:Type*}[TopologicalSpace X][ChartedSpace V X][IsManifold 𝓘(ℝ,V) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(t:ℝ→ℝ)
    (P:ℝ→X→X)(G:ℝ→ℝ×X→ℝ×X)(J:ℝ×X→M)
    (γ:(x:X)→TangentSpace 𝓘(ℝ,V) x→L[ℝ]TangentSpace 𝓘(ℝ,V) x→L[ℝ]ℝ)
    (Ω:Set (ℝ×X))(op:IsOpen Ω)
    (gs:∀s,ContMDiff (RModel.prod 𝓘(ℝ,V)) (RModel.prod 𝓘(ℝ,V)) ∞ (G s))
    (ps:∀s,ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (P s))
    (js:∀w∈Ω,ContMDiffAt (RModel.prod 𝓘(ℝ,V)) STModel ∞ J w)
    (act:∀s w,w∈Ω→G s w∈Ω ∧ J (G s w)=H.flow.eval (t s) (J w))
    (slide:∀s w,(G s w).2=P s w.2)
    (back:∀w∈Ω,∃s,(G s w).1=0)
    (isom:∀s x (v u:TangentSpace 𝓘(ℝ,V) x),γ (P s x) (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (P s) x v) (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (P s) x u)=γ x v u):
    let I:=𝓘(ℝ,V);let K:=RModel.prod I;let π:ℝ×X→X:=Prod.snd
    let m:=fun w:ℝ×X=>mfderiv K STModel J w
    let l:=fun w:ℝ×X=>mfderiv K I π w
    (∀z∈Ω,z.1=0→∀v u:TangentSpace K z,H.g (J z) (m z v) (m z u)=γ z.2 (l z v) (l z u))→
    ∀z∈Ω,∀v u:TangentSpace K z,H.g (J z) (m z v) (m z u)=γ z.2 (l z v) (l z u):=by
  intro I K π m l central w hw v u
  obtain ⟨s,hz⟩:=back w hw
  let A:=H.flow.eval (t s);let z:=G s w;let A':=mfderiv STModel STModel A (J w)
  let g':=mfderiv K K (G s) w;let p':=mfderiv I I (P s) w.2
  have ast:=H.metric_stationary (t s)
  have pr:ContMDiff K I ∞ π:=contMDiff_snd
  have valid:=act s w hw
  have hact:J∘G s=ᶠ[𝓝 w]A∘J:=by
    filter_upwards [op.mem_nhds hw] with x hx;exact (act s x hx).2
  have regl:= (gs s).mdifferentiable (by decide) w
  have h1(u:TangentSpace K w):m z (g' u)=A' (m w u):=by
    have e:=hact.mfderiv_eq (I:=K) (I':=STModel)
    rw [mfderiv_comp w ((js z valid.1).mdifferentiableAt (by decide)) regl,
      mfderiv_comp w (ast.1.mdifferentiable (by decide) (J w)) ((js w hw).mdifferentiableAt (by decide))] at e
    exact DFunLike.congr_fun e u
  have h2(u:TangentSpace K w):l z (g' u)=p' (l w u):=by
    have ea:π∘G s=P s∘π:=funext (slide s)
    have e:mfderiv K I (π∘G s) w=mfderiv K I (P s∘π) w:=ea ▸ rfl
    change mfderiv K I (π∘G s) w=mfderiv K I (P s∘π) w at e
    rw [mfderiv_comp w (pr.mdifferentiable (by decide) _) regl,
      mfderiv_comp w ((ps s).mdifferentiable (by decide) _) (pr.mdifferentiable (by decide) _)] at e
    exact DFunLike.congr_fun e u
  have move:=central z valid.1 hz (g' v) (g' u)
  rw [h1,h1,h2,h2] at move
  have jz:J z=A (J w):=valid.2
  have cz:z.2=P s w.2:=slide s w
  rw [jz,cz] at move
  exact ((ast.2 (J w) (m w v) (m w u)).trans move).trans (isom s w.2 _ _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_material_spacetime_immersion_has_its_initial_physical_screen_metric_at_all_reached_times_from_the_actual_Killing_and_angular_isometries
