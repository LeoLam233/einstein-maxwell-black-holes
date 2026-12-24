import C30RSeatEndsOriginalSmoothSheetClock
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {E F U V X Y:Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
  [TopologicalSpace U][TopologicalSpace V]
  {I:ModelWithCorners ℝ E U}{J:ModelWithCorners ℝ F V}
  [TopologicalSpace X][ChartedSpace U X][IsManifold I ∞ X]
  [TopologicalSpace Y][ChartedSpace V Y][IsManifold J ∞ Y]
private theorem injective_tangent_of_smooth_left_inverse (A:X→Y)(B:Y→X)
    (hA:ContMDiff I J ∞ A)(hB:ContMDiff J I ∞ B)(inv:LeftInverse B A)(x:X):
    Injective (mfderiv I J A x):=by
  have eq:B∘A=id:=funext inv
  have c:=mfderiv_comp x (hB.mdifferentiable (by decide) (A x)) (hA.mdifferentiable (by decide) x)
  rw [eq,mfderiv_id] at c
  intro u v h
  have j:=congrArg (mfderiv J I B (A x)) h
  have left(w:TangentSpace I x):(mfderiv J I B (A x)) (mfderiv I J A x w)=w:=by
    -- The fibres of a model with corners have the very same model vector
    -- type even if the pointwise inverse only holds propositionally.
    exact (congrArg (fun L:E→L[ℝ]E=>L w) c).symm
  exact (left u).symm.trans (j.trans (left v))

/-- The physically attained part of a full stationary sheet is swept by
translates of the zero cut.  Exact local equivariance transports the actual
initial rank, rather than postulating a nonfocal Jacobi field at each later
time. Self-intersections in the physical spacetime are allowed. -/
theorem every_attained_translate_of_the_zero_section_inherits_the_smoothness_and_injective_derivative_of_the_same_material_map_from_equivariance_on_the_open_reached_sheet
    (Ω Z:Set X)(op:IsOpen Ω)(G:ℝ→X→X)(A:ℝ→Y→Y)(f:X→Y)
    (Gs:∀s,ContMDiff I I ∞ (G s))(As:∀s,ContMDiff J J ∞ (A s))
    (Ginv:∀s,LeftInverse (G (-s)) (G s))(Ainv:∀s,LeftInverse (A (-s)) (A s))
    (keep:∀s,MapsTo (G s) Ω Ω)
    (action:∀s z,z∈Ω→f (G s z)=A s (f z))
    (att:∀w∈Ω,∃s z,z∈Z ∧ G s z=w)
    (seed:∀z∈Z,ContMDiffAt I J ∞ f z ∧ Injective (mfderiv I J f z)):
    ∀w∈Ω,ContMDiffAt I J ∞ f w ∧ Injective (mfderiv I J f w):=by
  intro w hw
  obtain ⟨s,z,hz,hit⟩:=att w hw
  have inv:G (-s) w=z:=hit ▸ Ginv s z
  have rev(x:X):G s (G (-s) x)=x:=by simpa using Ginv (-s) x
  have ag:∀ᶠ u in 𝓝 w,f u=A s (f (G (-s) u)):=by
    filter_upwards [op.mem_nhds hw] with u hu
    have h:=action s (G (-s) u) (keep (-s) hu)
    rwa [rev] at h
  have fz:ContMDiffAt I J ∞ f (G (-s) w) ∧ Injective (mfderiv I J f (G (-s) w)):=inv.symm ▸ seed z hz
  have g₀:ContMDiffAt I I ∞ (G (-s)) w:=(Gs _).contMDiffAt
  have f₀:ContMDiffAt I J ∞ (f∘G (-s)) w:=fz.1.comp w g₀
  have a₀:ContMDiffAt J J ∞ (A s) (f (G (-s) w)):=(As _).contMDiffAt
  have t:ContMDiffAt I J ∞ (A s∘f∘G (-s)) w:=a₀.comp w f₀
  have germ:f=ᶠ[𝓝 w](A s∘f∘G (-s)):=ag
  refine ⟨t.congr_of_eventuallyEq germ,?_⟩
  have eq₁:=mfderiv_comp w (a₀.mdifferentiableAt (by decide)) (f₀.mdifferentiableAt (by decide))
  have eq₂:=mfderiv_comp w (fz.1.mdifferentiableAt (by decide)) (g₀.mdifferentiableAt (by decide))
  have g_inj:=injective_tangent_of_smooth_left_inverse (G (-s)) (G s) (Gs _) (Gs s) rev w
  have a_inj:=injective_tangent_of_smooth_left_inverse (A s) (A (-s)) (As s) (As _) (Ainv s) (f (G (-s) w))
  rw [germ.mfderiv_eq,eq₁,eq₂]
  exact a_inj.comp (fz.2.comp g_inj)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_attained_translate_of_the_zero_section_inherits_the_smoothness_and_injective_derivative_of_the_same_material_map_from_equivariance_on_the_open_reached_sheet
